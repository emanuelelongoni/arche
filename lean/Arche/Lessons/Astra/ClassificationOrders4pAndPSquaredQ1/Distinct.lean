import Mathlib
import Arche.Drills.Items.TwentyAndTwentyEight
import Arche.Lessons.PGroups.QuaternionQuotient

namespace Arche.Lessons.Astra.ClassificationOrders4pAndPSquaredQ1.Distinct
open Arche.Drills.Items.TwentyAndTwentyEight Subgroup

abbrev C (n : ℕ) := Multiplicative (ZMod n)
abbrev V := Multiplicative (ZMod 2 × ZMod 2)

def Four (G : Type) [Group G] := ∃ x : G, orderOf x = 4

structure Row (p : ℕ) (G : Type) [Group G] (cyc : Bool) (z i j : ℕ) : Prop where
  size : Nat.card G = 4*p
  abelian : Comm G ↔ z = 4*p
  centre : Nat.card (center G) = z
  invol : count G 2 = i
  twice : count G (2*p) = j
  four : Four G ↔ cyc = true
  syl : ∀ P : Sylow 2 G, Nat.card P = 4 ∧
    (cyc = true → Nonempty (P ≃* C 4)) ∧ (cyc = false → Nonempty (P ≃* V))

variable {p z i j : ℕ} {G : Type} [Group G] {cyc : Bool}

lemma row [Finite G] (hp : p.Prime) (odd : Odd p) (size : Nat.card G = 4*p)
    (centre : Nat.card (center G) = z) (invol : count G 2 = i) (twice : count G (2*p) = j)
    (four : Four G ↔ cyc = true) : Row p G cyc z i j := by
  refine ⟨size,?_,centre,invol,twice,four,?_⟩
  · constructor
    · intro ab
      have h : center G = ⊤ := top_unique fun g _ => mem_center_iff.mpr (fun x => ab x g)
      rw [← centre,h,Subgroup.card_top,size]
    · intro hz
      have h := Subgroup.eq_top_of_card_eq (center G) (centre.trans (hz.trans size.symm))
      exact fun x y => mem_center_iff.mp (show y ∈ center G by rw [h]; trivial) x
  intro P
  have hc : Nat.card P = 4 := by
    rw [P.card_eq_multiplicity,size]
    have hn : 4*p ≠ 0 := by have := hp.pos; omega
    have low := (Nat.prime_two.pow_dvd_iff_le_factorization (n := 4*p) (k := 2) hn).mp
      (show 2^2 ∣ 4*p from dvd_mul_right _ _)
    have hi := mt (Nat.prime_two.pow_dvd_iff_le_factorization (n := 4*p) (k := 3) hn).mpr
      (by obtain ⟨r,hr⟩ := odd; norm_num; omega)
    rw [show (4*p).factorization 2 = 2 by omega]
    decide
  refine ⟨hc,?_,?_⟩
  · intro yes
    obtain ⟨x,hx⟩ := four.mpr yes
    have h : Nat.card (zpowers x) = 2 ^ (Nat.card G).factorization 2 :=
      (Nat.card_zpowers x).trans (hx.trans (hc.symm.trans P.card_eq_multiplicity))
    let Q := Sylow.ofCard (zpowers x) h
    let y : Q := ⟨x,mem_zpowers _⟩
    have hy : orderOf y = 4 := (orderOf_submonoid (H := Q.toSubgroup.toSubmonoid) y).symm.trans hx
    let e := P.equiv Q
    have hP : IsCyclic P := isCyclic_of_orderOf_eq_card (e.symm y)
      ((e.symm.orderOf_eq y).trans (hy.trans hc.symm))
    exact ⟨(zmodMulEquivOfGenerator hP.exists_generator.choose_spec hc).symm⟩
  · intro no
    have : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    have klein : IsKleinFour P := by
      refine ⟨hc,(Monoid.exponent_eq_prime_iff Nat.prime_two).mpr ?_⟩
      intro x hx
      have h := orderOf_dvd_natCard x
      rw [hc] at h
      have not4 : orderOf x ≠ 4 := fun e => by
        have := four.mp ⟨x,(orderOf_submonoid (H := P.toSubgroup.toSubmonoid) x).trans e⟩
        simp [no] at this
      have not1 : orderOf x ≠ 1 := mt orderOf_eq_one_iff.mp hx
      have : ∀ n : ℕ, n ∣ 4 → n ≠ 4 → n ≠ 1 → n = 2 := by
        intro n hd
        have := Nat.le_of_dvd (by decide : 0 < 4) hd
        interval_cases n <;> simp_all
      exact this _ h not4 not1
    exact IsKleinFour.nonempty_mulEquiv

lemma separate {G' : Type} [Group G'] {z' i' j' : ℕ} {cyc' : Bool}
    (a : Row p G cyc z i j) (b : Row p G' cyc' z' i' j') (e : G ≃* G') :
    z = z' ∧ cyc = cyc' := by
  have h := Nat.card_congr ((center G).equivMapOfInjective e.toMonoidHom e.injective).toEquiv
  have he : (center G).map e.toMonoidHom = center G' := map_center_eq e
  rw [he,a.centre,b.centre] at h
  have f : Four G ↔ Four G' := by
    constructor
    · rintro ⟨x,hx⟩; exact ⟨e x,(e.orderOf_eq x).trans hx⟩
    · rintro ⟨x,hx⟩; exact ⟨e.symm x,(e.symm.orderOf_eq x).trans hx⟩
  rw [a.four,b.four] at f
  exact ⟨h,by simpa using f⟩

end Arche.Lessons.Astra.ClassificationOrders4pAndPSquaredQ1.Distinct
