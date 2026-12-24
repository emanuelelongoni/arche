import Mathlib.GroupTheory.Sylow

namespace Arche.Developments.SylowAllNormalProductOfItsSylows.Claim01

/-- Let exactly two primes `p` and `q` divide the order of the finite group `G`, and let `P` and `Q`
be Sylow subgroups for them. Then every element of `G` is `x * y` for exactly one pair of an `x` in
`P` and a `y` in `Q`. The proof is the one of the reading: `P` and `Q` meet in the identity because
the orders have no common factor, so the products are all different, and there are
`|P| * |Q| = |G|` of them. -/
theorem certificate (G : Type*) [Group G] [Finite G] (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) (hG : (Nat.card G).primeFactors = {p, q}) (P : Sylow p G) (Q : Sylow q G) :
    ∀ g : G, ∃! z : P × Q, (z.1 : G) * z.2 = g := by
  -- an element of both has an order dividing both orders
  have meet : ∀ g : G, g ∈ P → g ∈ Q → g = 1 := by
    intro g hp hq
    have a : orderOf (⟨g, hp⟩ : P) ∣ Nat.card P := orderOf_dvd_natCard _
    have b : orderOf (⟨g, hq⟩ : Q) ∣ Nat.card Q := orderOf_dvd_natCard _
    rw [← Subgroup.orderOf_coe] at a b
    have c : Nat.Coprime (Nat.card P) (Nat.card Q) :=
      IsPGroup.coprime_card_of_ne p q hpq _ _ P.isPGroup Q.isPGroup
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes c a b)
  -- so the products are all different
  have inj : Function.Injective fun z : P × Q => (z.1 : G) * z.2 := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ h
    have h : (x : G) * y = x' * y' := h
    have e : (x' : G)⁻¹ * x = y' * (y : G)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq, mul_assoc, h, inv_mul_cancel_left]
    have one := meet _ (mul_mem (inv_mem x'.2) x.2) (e ▸ mul_mem y'.2 (inv_mem y.2))
    have ex : x' = x := Subtype.ext (inv_mul_eq_one.mp one)
    have ey : y' = y := Subtype.ext (mul_inv_eq_one.mp (e ▸ one))
    rw [ex, ey]
  -- and there are as many as elements of the group
  have count : Nat.card (P × Q) = Nat.card G := by
    have hP : Nat.card P = p ^ (Nat.card G).factorization p := P.card_eq_multiplicity
    have hQ : Nat.card Q = q ^ (Nat.card G).factorization q := Q.card_eq_multiplicity
    have h := Nat.prod_primeFactors_pow_factorization (n := Nat.card G) Nat.card_pos.ne'
    rw [hG, Finset.prod_pair hpq] at h
    rw [Nat.card_prod]
    exact (congrArg₂ (· * ·) hP hQ).trans h.symm
  exact fun g => ((Nat.bijective_iff_injective_and_card _).mpr ⟨inj, count⟩).existsUnique g

end Arche.Developments.SylowAllNormalProductOfItsSylows.Claim01
