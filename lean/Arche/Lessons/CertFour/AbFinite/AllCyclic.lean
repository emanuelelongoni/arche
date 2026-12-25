import Arche.Lessons.CertFour.AbFinite.Cauchy

set_option autoImplicit false

namespace Arche.Lessons.CertFour.AbFinite.AllCyclic

open Shared

universe u

/-- `n` squarefree: elements of order `p`, one for each prime `p ∣ n`, multiply to a generator. -/
theorem cyclic_of_squarefree {n : ℕ} (hn : 0 < n) (sf : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ n)
    (G : Type u) [CommGroup G] (hG : Nat.card G = n) : IsCyclic G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have build (s : Finset ℕ) (hs : s ⊆ n.primeFactors) : ∃ g : G, orderOf g = ∏ p ∈ s, p := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by simp⟩
    | insert q s hq ih =>
      obtain ⟨g, hg⟩ := ih fun p hp => hs (Finset.mem_insert_of_mem hp)
      have mem := hs (Finset.mem_insert_self q s)
      have prime := Nat.prime_of_mem_primeFactors mem
      obtain ⟨x, hx⟩ := (Cauchy.by_quotient G q prime
        (hG ▸ Nat.dvd_of_mem_primeFactors mem)).1
      have cop : Nat.Coprime q (∏ p ∈ s, p) := Nat.Coprime.prod_right fun p hp =>
        (Nat.coprime_primes prime (Nat.prime_of_mem_primeFactors
          (hs (Finset.mem_insert_of_mem hp)))).mpr fun e => hq (e ▸ hp)
      refine ⟨x * g, ?_⟩
      rw [(Commute.all x g).orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hx, hg]; exact cop),
        hx, hg, Finset.prod_insert hq]
  obtain ⟨g, hg⟩ := build _ subset_rfl
  have free : Squarefree n := Nat.squarefree_iff_prime_squarefree.mpr fun p hp h =>
    sf p hp (by rwa [sq])
  exact isCyclic_of_orderOf_eq_card g (by rw [hg, Nat.prod_primeFactors_of_squarefree free, hG])

/-- `p ^ 2 ∣ n`: in `C_p × C_{n/p}`, of order `n`, every order divides `n / p`. -/
theorem witness {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (h : p ^ 2 ∣ n) :
    Nat.card (Multiplicative (ZMod p) × Multiplicative (ZMod (n / p))) = n ∧
      ¬ IsCyclic (Multiplicative (ZMod p) × Multiplicative (ZMod (n / p))) := by
  obtain ⟨c, rfl⟩ := h
  have q : p ^ 2 * c / p = p * c := by
    rw [sq, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
  rw [q]
  have cpos : 0 < c := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hn
  have size : Nat.card (Multiplicative (ZMod p) × Multiplicative (ZMod (p * c))) = p ^ 2 * c := by
    rw [Nat.card_prod]
    change Nat.card (ZMod p) * Nat.card (ZMod (p * c)) = _
    rw [Nat.card_zmod, Nat.card_zmod]; ring
  refine ⟨size, fun cyc => ?_⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard
    (α := Multiplicative (ZMod p) × Multiplicative (ZMod (p * c)))
  have own (k : ℕ) (y : Multiplicative (ZMod k)) : y ^ k = 1 := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have dead : g ^ (p * c) = 1 :=
    Prod.ext (by rw [Prod.pow_fst, pow_mul, own, one_pow]; rfl) (by rw [Prod.pow_snd, own]; rfl)
  have le := Nat.le_of_dvd (Nat.mul_pos hp.pos cpos) (orderOf_dvd_of_pow_eq_one dead)
  rw [hg, size] at le
  have : p * c < p ^ 2 * c :=
    Nat.mul_lt_mul_of_pos_right (by nlinarith [hp.one_lt]) cpos
  omega

/-- grp.abelian.all-abelian-groups-of-order-n-cyclic.proof-multiply-elements-of-prime-order. -/
theorem by_elements (n : ℕ) (hn : 0 < n) :
    (∀ (G : Type u) [CommGroup G], Nat.card G = n → IsCyclic G) ↔
      ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ n := by
  constructor
  · intro all p hp h
    obtain ⟨size, not⟩ := witness hn hp h
    have e : ULift.{u} (Multiplicative (ZMod p) × Multiplicative (ZMod (n / p))) ≃*
      Multiplicative (ZMod p) × Multiplicative (ZMod (n / p)) := MulEquiv.ulift
    exact not (e.isCyclic.mp (all _ (by rw [Nat.card_congr e.toEquiv, size])))
  · intro sf G _ hG
    exact cyclic_of_squarefree hn sf G hG

end Arche.Lessons.CertFour.AbFinite.AllCyclic
