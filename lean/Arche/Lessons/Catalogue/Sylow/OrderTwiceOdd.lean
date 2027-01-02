import Mathlib.GroupTheory.Transfer
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

/-! # Groups of order twice an odd number

Two proofs that such a group has exactly one subgroup of index two, the set of its elements of odd
order: by the sign of the left translations, and by Burnside's normal complement theorem. -/

namespace Arche.Lessons.Catalogue.Sylow.OrderTwiceOdd

open Subgroup

variable {G : Type*} [Group G] {k : ℕ}

/-- The statement of the theorem. -/
def Conclusion (G : Type*) [Group G] (k : ℕ) : Prop :=
  ∃ H : Subgroup G, (∀ L : Subgroup G, L.index = 2 ↔ L = H) ∧ H.Normal ∧
    (∀ x : G, x ∈ H ↔ Odd (orderOf x)) ∧ (1 < k → ¬ IsSimpleGroup G)

omit [Group G] in
lemma finite (hG : Nat.card G = 2 * k) (hk : Odd k) : Finite G :=
  Nat.finite_of_card_ne_zero (by rw [hG]; have := hk.pos; omega)

lemma card_of_index (hG : Nat.card G = 2 * k) {L : Subgroup G} (hL : L.index = 2) :
    Nat.card L = k := by
  have := L.card_mul_index
  rw [hL, hG] at this
  omega

/-- The elements of a subgroup of index two have odd order, by Lagrange's theorem. -/
lemma odd_of_mem (hG : Nat.card G = 2 * k) (hk : Odd k) {L : Subgroup G} (hL : L.index = 2)
    {x : G} (hx : x ∈ L) : Odd (orderOf x) :=
  Odd.of_dvd_nat hk (card_of_index hG hL ▸ L.orderOf_dvd_natCard hx)

/-- The common end of the two proofs. -/
lemma conclude (hG : Nat.card G = 2 * k) (hk : Odd k) (H : Subgroup G) (hn : H.Normal)
    (hi : H.index = 2) (hodd : ∀ x : G, Odd (orderOf x) → x ∈ H) : Conclusion G k := by
  have := finite hG hk
  refine ⟨H, fun L => ⟨fun hL => ?_, fun h => h ▸ hi⟩, hn,
    fun x => ⟨odd_of_mem hG hk hi, hodd x⟩, fun h1 hs => ?_⟩
  · exact eq_of_le_of_card_ge (fun x hx => hodd x (odd_of_mem hG hk hL hx))
      (by rw [card_of_index hG hL, card_of_index hG hi])
  · have c := card_of_index hG hi
    have := hs
    rcases hn.eq_bot_or_eq_top with h | h
    · rw [h, card_bot] at c; omega
    · rw [h, index_top] at hi; omega

/-- An element of order two moves every point under left translation, so its translation is a
product of `k` disjoint transpositions, and is odd. -/
lemma sign_translation [Fintype G] [DecidableEq G] (hG : Nat.card G = 2 * k) (hk : Odd k) {t : G}
    (ht : orderOf t = 2) : Equiv.Perm.sign (MulAction.toPermHom G G t) = -1 := by
  have sq : (MulAction.toPermHom G G t) ^ 2 = 1 := by
    rw [← map_pow, ← ht, pow_orderOf_eq_one, map_one]
  have none : IsEmpty (Function.fixedPoints (MulAction.toPermHom G G t)) := by
    refine ⟨fun ⟨x, hx⟩ => ?_⟩
    have h : t * x = x := hx
    rw [mul_eq_right.mp h, orderOf_one] at ht
    omega
  have zero : Fintype.card (Function.fixedPoints (MulAction.toPermHom G G t)) = 0 :=
    Fintype.card_eq_zero_iff.mpr none
  rw [Equiv.Perm.sign_of_pow_two_eq_one sq, zero, ← Nat.card_eq_fintype_card, hG, Nat.sub_zero, Nat.mul_div_cancel_left _ two_pos, hk.neg_one_pow]

/-- A group of order `2 * k`, `k` odd, has exactly one subgroup of index `2`; it is normal, its
elements are the elements of odd order, and for `k > 1` the group is not simple. Proof by the parity
of the left translations. Atom: `grp.sylow.twice-odd-order.proof-parity-of-translations`. -/
theorem by_parity (hG : Nat.card G = 2 * k) (hk : Odd k) : Conclusion G k := by
  classical
  have := finite hG hk
  have := Fintype.ofFinite G
  have := Fact.mk Nat.prime_two
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (hG ▸ dvd_mul_right 2 k)
  let ε : G →* ℤˣ := Equiv.Perm.sign.comp (MulAction.toPermHom G G)
  have hε : ε t = -1 := sign_translation hG hk ht
  refine conclude hG hk ε.ker inferInstance ?_ ?_
  · have onto : ε.range = ⊤ := by
      refine eq_top_iff.mpr fun u _ => ?_
      rcases Int.units_eq_one_or u with rfl | rfl
      · exact one_mem _
      · exact ⟨t, hε⟩
    rw [index_ker, onto, card_top, Nat.card_eq_fintype_card]
    rfl
  · intro g hg
    have h : ε g ^ orderOf g = 1 := by rw [← map_pow, pow_orderOf_eq_one, map_one]
    rcases Int.units_eq_one_or (ε g) with e | e
    · exact e
    · rw [e, hg.neg_one_pow] at h
      exact absurd h (by decide)

/-- The same theorem, by a normal complement to a Sylow `2`-subgroup.
Atom: `grp.sylow.twice-odd-order.proof-normal-complement`. -/
theorem by_normal_complement (hG : Nat.card G = 2 * k) (hk : Odd k) : Conclusion G k := by
  have := finite hG hk
  have := Fact.mk Nat.prime_two
  obtain ⟨P⟩ := Sylow.nonempty (p := 2) (G := G)
  have hP : Nat.card P = 2 := by
    have nd : ¬ 2 ∣ k := fun h => (Nat.not_even_iff_odd.mpr hk) (even_iff_two_dvd.mpr h)
    have f : (2 * k).factorization 2 = 1 := by
      rw [Nat.factorization_mul two_ne_zero hk.pos.ne', add_apply,
        Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd nd]
    rw [P.card_eq_multiplicity, hG, f, pow_one]
  -- `P` is central in its normaliser
  have central : normalizer (P : Set G) ≤ centralizer (P : Set G) := by
    intro g hg
    rw [mem_centralizer_iff]
    intro x hx
    by_cases h1 : x = 1
    · rw [h1, one_mul, mul_one]
    obtain ⟨t, -, only⟩ := (Nat.card_eq_two_iff' (1 : P)).mp hP
    have hy : g * x * g⁻¹ ∈ (P : Set G) := (mem_normalizer_iff.mp hg x).mp hx
    have a := only ⟨x, hx⟩ fun h => h1 (congrArg Subtype.val h)
    have b := only ⟨_, hy⟩ fun h => h1 (conj_eq_one_iff.mp (congrArg Subtype.val h))
    have c : g * x * g⁻¹ = x := congrArg Subtype.val (b.trans a.symm)
    exact (mul_inv_eq_iff_eq_mul.mp c).symm
  let N := (MonoidHom.transferSylow P central).ker
  have comp : IsComplement' N (P : Subgroup G) :=
    MonoidHom.ker_transferSylow_isComplement' P central
  have hN : N.index = 2 := by rw [comp.symm.index_eq_card]; exact hP
  refine conclude hG hk N inferInstance hN fun g hg => ?_
  -- the image of `g` in the quotient of order two is trivial
  rw [← QuotientGroup.eq_one_iff, ← orderOf_eq_one_iff]
  have a : orderOf (g : G ⧸ N) ∣ orderOf g := orderOf_map_dvd (QuotientGroup.mk' N) g
  have b : orderOf (g : G ⧸ N) ∣ 2 := by
    have c : Nat.card (G ⧸ N) = 2 := hN
    exact (orderOf_dvd_natCard (g : G ⧸ N)).trans c.dvd
  exact Nat.eq_one_of_dvd_coprimes (Nat.coprime_two_right.mpr hg) a b

end Arche.Lessons.Catalogue.Sylow.OrderTwiceOdd
