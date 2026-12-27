import Mathlib

namespace Arche.Lessons.Astra.ExtensionsAllSylowCyclic1.IsoNumbers
open Subgroup

/-- Lift the generator exponent by adding the order times the product of
the primes of n dividing neither the exponent nor the order. -/
lemma adjust {n j d : ℕ} [NeZero n] (hj : j.Coprime d) :
    ∃ k : ℕ, k.Coprime n ∧ k ≡ j [MOD d] := by
  let S := n.primeFactors.filter fun p => ¬ p ∣ j ∧ ¬ p ∣ d
  let t := S.prod id
  refine ⟨j + d*t, ?_, by simp [Nat.ModEq]⟩
  apply Nat.coprime_of_dvd
  intro p pp pk pn
  have nj : ¬ p ∣ j := by
    intro pj
    have pd := Nat.dvd_sub pk pj
    rw [add_comm, Nat.add_sub_cancel] at pd
    rcases pp.dvd_mul.mp pd with pd|pt
    · exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,pp,pj,pd⟩ hj
    · obtain ⟨q,hq,pq⟩ := (pp.prime.dvd_finsetProd_iff id).mp pt
      obtain ⟨hqn,nq,_⟩ := Finset.mem_filter.mp hq
      have eq := (Nat.prime_dvd_prime_iff_eq pp (Nat.prime_of_mem_primeFactors hqn)).mp pq
      exact nq (eq ▸ pj)
  apply nj
  have pd : p ∣ d*t := by
    by_cases h : p ∣ d
    · exact h.mul_right t
    have hp : p ∈ S := Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨pp,pn,NeZero.ne _⟩,nj,h⟩
    exact (Finset.dvd_prod_of_mem id hp).mul_left d
  have H := Nat.dvd_sub pk pd
  rwa [Nat.add_sub_cancel] at H

lemma change {G : Type*} [Group G] [Finite G] {x y : G} {n : ℕ} [NeZero n]
    (he : zpowers x = zpowers y) :
    ∃ k : ℕ, k.Coprime n ∧ x ^ k = y := by
  have hy : y ∈ zpowers x := he.symm ▸ mem_zpowers y
  obtain ⟨j, hj⟩ := mem_powers_iff_mem_zpowers.mpr hy
  change x ^ j = y at hj
  have hx : x ∈ zpowers (x ^ j) := by rw [hj, ← he]; exact mem_zpowers _
  obtain ⟨k,hk,em⟩ := adjust (n := n) (d := orderOf x) (j := j) (mem_zpowers_pow_iff.mp hx)
  exact ⟨k,hk,(pow_eq_pow_of_modEq em (pow_orderOf_eq_one x)).trans hj⟩

def Local {m : ℕ} (H : Subgroup (ZMod m)ˣ) : Prop :=
  ∀ p : ℕ, p.Prime → ∀ hp : p ∣ m, H.map (ZMod.unitsMap hp) ≠ ⊥

theorem local_iff {m : ℕ} {r : ℤ} (u : (ZMod m)ˣ) (hu : u.val = r) :
    Local (zpowers u) ↔ Int.gcd m (r - 1) = 1 := by
  have e (p : ℕ) (hp : p ∣ m) :
      (zpowers u).map (ZMod.unitsMap hp) = ⊥ ↔ p ∣ (r-1).natAbs := by
    rw [MonoidHom.map_zpowers, zpowers_eq_bot, ← Units.val_inj, Units.val_one,
      ← Int.natCast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_one,
      sub_eq_zero]
    change (ZMod.castHom hp (ZMod p)) u.val = 1 ↔ _
    rw [hu, map_intCast]
  have gcd : Int.gcd m (r - 1) = Nat.gcd m (r - 1).natAbs := by simp [Int.gcd]
  rw [gcd, ← Nat.coprime_iff_gcd_eq_one, ← not_not (a := Nat.Coprime _ _),
    Nat.Prime.not_coprime_iff_dvd]
  simp only [Local, ne_eq, e, not_exists, not_and]

end Arche.Lessons.Astra.ExtensionsAllSylowCyclic1.IsoNumbers
