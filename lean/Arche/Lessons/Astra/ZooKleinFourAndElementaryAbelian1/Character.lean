import Mathlib

namespace Arche.Lessons.Astra.ZooKleinFourAndElementaryAbelian1.Character
open Subgroup
abbrev C (n : ℕ) := Multiplicative (ZMod n)
abbrev V := C 2 × C 2
variable {G : Type*} [Group G] (h : Nat.card G = 4)

private lemma size (n : ℕ) : Nat.card (C n) = n := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

private lemma squares : ∀ x : V, x * x = 1 := by decide

set_option synthInstance.maxSize 4096 in
private lemma remaining : ∀ x y z : V, x ≠ 1 → y ≠ 1 → x ≠ y →
    z ≠ 1 → z ≠ x → z ≠ y → z = x*y := by decide

def Result (G : Type*) [Group G] :=
  ((∀ g : G, orderOf g ≠ 4) → Nonempty (G ≃* V)) ∧
  (Nonempty (G ≃* C 4) ∨ Nonempty (G ≃* V)) ∧
  ¬ (Nonempty (G ≃* C 4) ∧ Nonempty (G ≃* V))

include h

private lemma consequence (klein : (∀ g : G, orderOf g ≠ 4) → Nonempty (G ≃* V)) :
    Result G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  refine ⟨klein,?_,?_⟩
  · by_cases t : ∃ x : G, orderOf x = 4
    · obtain ⟨x,hx⟩ := t
      have := isCyclic_of_orderOf_eq_card x (hx.trans h.symm)
      exact .inl ⟨mulEquivOfCyclicCardEq (h.trans (size 4).symm)⟩
    · exact .inr (klein (not_exists.mp t))
  · rintro ⟨⟨a⟩,⟨b⟩⟩
    let e := a.symm.trans b
    have d : orderOf (e (.ofAdd 1)) ∣ 2 :=
      orderOf_dvd_iff_pow_eq_one.mpr (by rw [sq,squares])
    rw [e.orderOf_eq,orderOf_ofAdd_eq_addOrderOf,ZMod.addOrderOf_one] at d
    norm_num at d

private lemma label : ∃ e : G ≃ V, e 1 = 1 := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨e⟩ := Finite.card_eq.mp (show Nat.card G = Nat.card V by
    rw [h,Nat.card_prod,size])
  exact ⟨e.trans (Equiv.swap (e 1) 1),Equiv.swap_apply_left _ _⟩

private lemma orders (no : ∀ g : G, orderOf g ≠ 4) (x : G) (ne : x ≠ 1) :
    orderOf x = 2 := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have d := orderOf_dvd_natCard x
  rw [h] at d
  have := no x
  have n := mt orderOf_eq_one_iff.mp ne
  have lt := Nat.le_of_dvd (by decide : 0 < 4) d
  interval_cases orderOf x <;> norm_num at *

private lemma self (no : ∀ g : G, orderOf g ≠ 4) (x : G) : x*x = 1 := by
  by_cases e : x = 1
  · simp [e]
  rw [←sq,←orders h no x e,pow_orderOf_eq_one]

theorem table : Result G := by
  apply consequence h
  intro no
  obtain ⟨e,he⟩ := label h
  refine ⟨{ e with map_mul' := ?_ }⟩
  intro x y
  change e (x*y) = e x * e y
  by_cases hx : x = 1
  · simp [hx,he]
  by_cases hy : y = 1
  · simp [hy,he]
  by_cases eq : x = y
  · rw [eq,self h no,he,squares]
  have xy : x*y ≠ 1 := fun n => eq (mul_left_cancel ((self h no x).trans n.symm))
  refine remaining _ _ _ (he ▸ e.injective.ne hx) (he ▸ e.injective.ne hy)
    (e.injective.ne eq) (he ▸ e.injective.ne xy) (e.injective.ne ?_) (e.injective.ne ?_)
  · simpa using hy
  · simpa using hx

private lemma two (no : ∀ g : G, orderOf g ≠ 4) {x : G} (ne : x ≠ 1)
    {z : G} (hz : z ∈ zpowers x) : z = 1 ∨ z = x := by
  obtain ⟨k,rfl⟩ := mem_zpowers_iff.mp hz
  have v := orders h no x ne
  have alt : k ≡ 0 [ZMOD (orderOf x:ℤ)] ∨ k ≡ 1 [ZMOD (orderOf x:ℤ)] := by
    rw [v]
    simp only [Int.ModEq, Nat.cast_ofNat]
    omega
  rcases alt with a | a
  · exact Or.inl (by simpa using (zpow_eq_zpow_iff_modEq (x := x)).mpr a)
  · exact Or.inr (by simpa using (zpow_eq_zpow_iff_modEq (x := x)).mpr a)

theorem internalProduct : Result G := by
  apply consequence h
  intro no
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have inv (g : G) : g⁻¹ = g := inv_eq_of_mul_eq_one_right (self h no g)
  have comm (g k : G) : g*k = k*g := by
    calc
      _ = (g*k)⁻¹ := (inv _).symm
      _ = k*g := by rw [mul_inv_rev,inv,inv]
  let : CommGroup G := { ‹Group G› with mul_comm := comm }
  obtain ⟨e,he⟩ := label h
  let a : V := (.ofAdd 1,1)
  let b : V := (1,.ofAdd 1)
  let x := e.symm a
  let y := e.symm b
  have nx : x ≠ 1 := by
    rw [show x = e.symm a from rfl,Ne,e.symm_apply_eq,he]
    decide
  have ny : y ≠ 1 := by
    rw [show y = e.symm b from rfl,Ne,e.symm_apply_eq,he]
    decide
  have xy : x ≠ y := e.symm.injective.ne (show a ≠ b by decide)
  let H := zpowers x
  let L := zpowers y
  have ch : Nat.card H = 2 := (Nat.card_zpowers x).trans (orders h no x nx)
  have cl : Nat.card L = 2 := (Nat.card_zpowers y).trans (orders h no y ny)
  have dis : Disjoint H L := by
    rw [Subgroup.disjoint_def]
    intro z u v
    rcases two h no nx u with rfl|rfl
    · rfl
    exact (two h no ny v).resolve_right xy
  have comp := isComplement'_of_card_mul_and_disjoint (by rw [ch,cl,h]) dis
  let φ : H × L →* G := H.subtype.coprod L.subtype
  have bij : Function.Bijective φ := comp
  let α : H ≃* C 2 := mulEquivOfCyclicCardEq (ch.trans (size 2).symm)
  let β : L ≃* C 2 := mulEquivOfCyclicCardEq (cl.trans (size 2).symm)
  exact ⟨(MulEquiv.ofBijective φ bij).symm.trans (α.prodCongr β)⟩

end Arche.Lessons.Astra.ZooKleinFourAndElementaryAbelian1.Character
