import Mathlib.GroupTheory.ClassEquation
import Mathlib.GroupTheory.PGroup

namespace Arche.Developments.PgroupsCentreFixedByConjugation.Check05

open MulAction ConjClasses Subgroup

theorem certificate {G : Type*} [Group G] [Finite G] {p n : ℕ}
    (hp : p.Prime) (hn : 0 < n) (h : Nat.card G = p^n) :
    (∀ x : G, Nat.card (ConjClasses.mk x).carrier = (centralizer {ConjAct.toConjAct x}).index ∧
      Nat.card (ConjClasses.mk x).carrier ∣ p^n ∧ ∃ k ≤ n, Nat.card (ConjClasses.mk x).carrier = p^k) ∧
    (∀ x : G, Nat.card (ConjClasses.mk x).carrier = 1 ↔ x ∈ center G) ∧
    (∀ c ∈ noncenter G, ∃ k > 0, Nat.card c.carrier = p^k) ∧
    Nat.card (center G) + ∑ᶠ c ∈ noncenter G, Nat.card c.carrier = p^n ∧
    p ∣ Nat.card (center G) ∧ p ≤ Nat.card (center G) := by
  classical
  let _ := Fintype.ofFinite G
  have sizes (x : G) : Nat.card (ConjClasses.mk x).carrier = (centralizer {ConjAct.toConjAct x}).index := by
    rw [← ConjAct.stabilizer_eq_centralizer, index_stabilizer,
      ConjAct.orbit_eq_carrier_conjClasses, Nat.card_coe_set_eq]
  have divides (x : G) : Nat.card (ConjClasses.mk x).carrier ∣ p^n := by
    rw [sizes, ← h, Nat.card_congr (ConjAct.toConjAct (G := G)).toEquiv]
    exact index_dvd_card _
  have single (x : G) : Nat.card (ConjClasses.mk x).carrier = 1 ↔ x ∈ center G := by
    let _ := Fintype.ofFinite (orbit (ConjAct G) x)
    rw [← ConjAct.orbit_eq_carrier_conjClasses, Nat.card_eq_fintype_card,
      ← mem_fixedPoints_iff_card_orbit_eq_one, ConjAct.fixedPoints_eq_center] ; rfl
  have powers (c : ConjClasses G) (hc : c ∈ noncenter G) :
      ∃ k > 0, Nat.card c.carrier = p^k := by
    obtain ⟨x,rfl⟩ := c.exists_rep
    obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow hp).mp (divides x)
    refine ⟨k, Nat.pos_of_ne_zero ?_, hk⟩
    intro e
    have hx := (single x).mp (by simpa [e] using hk)
    exact (mk_bijOn G).mapsTo hx hc
  have eq := (Group.nat_card_center_add_sum_card_noncenter_eq_card G).trans h
  refine ⟨fun x => ⟨sizes x, divides x, (Nat.dvd_prime_pow hp).mp (divides x)⟩,
    single, powers, eq, ?_⟩
  rw [← finsum_set_coe_eq_finsum_mem (noncenter G), finsum_eq_sum_of_fintype] at eq
  have ds : p ∣ ∑ c : noncenter G, Nat.card c.val.carrier := by
    apply Finset.dvd_sum
    intro c _
    obtain ⟨k,hk,e⟩ := powers c c.property
    rw [e]
    exact dvd_pow_self p hk.ne'
  have dz := (Nat.dvd_add_left ds).mp (eq.symm ▸ dvd_pow_self p hn.ne' :
      p ∣ Nat.card (center G) + ∑ c : noncenter G, Nat.card c.val.carrier)
  exact ⟨dz, Nat.le_of_dvd Nat.card_pos dz⟩

#print axioms certificate

end Arche.Developments.PgroupsCentreFixedByConjugation.Check05
