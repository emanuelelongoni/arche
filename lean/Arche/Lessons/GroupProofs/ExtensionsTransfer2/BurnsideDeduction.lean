import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Sylow

/-! The deduction of Burnside's two-prime theorem from the theorem on classes of prime-power size. -/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.ExtensionsTransfer2.BurnsideDeduction

open Subgroup

universe u

/-- No simple group of this universe is finite with a conjugacy class of size `r^k`, `r` prime, `k ≥ 1`:
the theorem on classes of prime-power size, which the deduction assumes. -/
def PrimePowerClassTheorem : Prop :=
  ∀ (K : Type u) [Group K] [Finite K] (r k : ℕ), r.Prime → 1 ≤ k →
    (∃ c : ConjClasses K, Nat.card c.carrier = r ^ k) → ¬ IsSimpleGroup K

/-- Step 1: if `G` is not solvable and all smaller groups with an order dividing `|G|` are solvable, then
`G` is simple. -/
theorem simple_of_minimal {G : Type u} [Group G] [Finite G] (hG : ¬ Group.IsSolvable G)
    (ih : ∀ (K : Type u) [Group K], Nat.card K ∣ Nat.card G → Nat.card K < Nat.card G →
      Group.IsSolvable K) : IsSimpleGroup G := by
  have : Nontrivial G := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hG inferInstance
  refine ⟨fun N hN => ?_⟩
  by_contra! h
  have hmul := N.card_mul_index
  have h1 : 1 < Nat.card N := N.one_lt_card_iff_ne_bot.2 h.1
  have h2 : 1 < N.index := one_lt_index_of_ne_top h.2
  have : Group.IsSolvable N := ih N N.card_subgroup_dvd_card (by nlinarith)
  have : Group.IsSolvable (G ⧸ N) := ih (G ⧸ N) N.index_dvd_card (by
    change N.index < _; nlinarith)
  exact hG (Group.isSolvable_of_subgroup_quotient N)

/-- Step 2: a group of prime-power order is solvable. -/
theorem solvable_of_prime_pow {G : Type u} [Group G] [Finite G] {p n : ℕ} (hp : p.Prime)
    (h : Nat.card G = p ^ n) : Group.IsSolvable G := by
  have := Fact.mk hp
  have := (IsPGroup.of_card h).isNilpotent
  infer_instance

/-- Steps 3 to 5: in a simple group that is not abelian, of order `p^a q^b` with `p ≠ q` and `a ≥ 1`, a
nontrivial element of the centre of a Sylow `p`-subgroup has a class of size `q^k` with `k ≥ 1`. -/
theorem exists_class {G : Type u} [Group G] [Finite G] [IsSimpleGroup G]
    (hG : ¬ ∀ x y : G, x * y = y * x) {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 1 ≤ a) (h : Nat.card G = p ^ a * q ^ b) :
    ∃ (k : ℕ) (c : ConjClasses G), 1 ≤ k ∧ Nat.card c.carrier = q ^ k := by
  have := Fact.mk hp
  -- the centre of `G` is trivial
  have hZ : center G = ⊥ := (IsSimpleGroup.eq_bot_or_eq_top_of_normal (center G)).resolve_right
    fun e => hG fun x y => mem_center_iff.1 (e ▸ mem_top y) x
  -- a Sylow `p`-subgroup has order `p^a` and index `q^b`
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  have cop : (p ^ a).Coprime (q ^ b) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hp hq).2 hpq)
  have hPc : Nat.card P = p ^ a := by
    rw [P.card_eq_multiplicity, h, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero)
      (pow_ne_zero _ hq.ne_zero), hp.factorization_pow, hq.factorization_pow]
    simp [Finsupp.single_eq_of_ne hpq]
  have hPi : (P : Subgroup G).index = q ^ b := by
    have := (P : Subgroup G).card_mul_index
    rw [h] at this
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos a) (hPc ▸ this)
  -- a nontrivial `z` in the centre of `P`
  have : Nontrivial P := by
    rw [← Finite.one_lt_card_iff_nontrivial, hPc]; exact Nat.one_lt_pow (by omega) hp.one_lt
  have := P.isPGroup.center_nontrivial
  obtain ⟨z, hz⟩ := exists_ne (1 : center P)
  let c : G := z.1.1
  have hle : (P : Subgroup G) ≤ centralizer {c} := fun x hx => mem_centralizer_singleton_iff.2
    (congrArg Subtype.val (mem_center_iff.1 z.2 ⟨x, hx⟩))
  -- the class of `z` has `[G : C(z)]` elements, a divisor of `[G : P] = q^b`
  have hcl : Nat.card (ConjClasses.mk c).carrier = (centralizer {c}).index := by
    rw [index_centralizer_eq_ncard, ← Nat.card_coe_set_eq]
    rfl
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hq).1 (hPi ▸ index_dvd_of_le hle)
  refine ⟨k, ConjClasses.mk c, ?_, hcl.trans hk⟩
  -- a class with one element would make `z` central
  by_contra! h0
  rw [Nat.lt_one_iff.1 h0, pow_zero, index_eq_one] at hk
  have hc : c ∈ center G := mem_center_iff.2 fun g =>
    mem_centralizer_singleton_iff.1 (hk ▸ mem_top g)
  rw [hZ, mem_bot] at hc
  exact hz (Subtype.ext (Subtype.ext hc))

/-- grp.solvable.burnside-paqb.proof-prime-power-class. If no finite group with a conjugacy class of size
`r^k`, `r` prime and `k ≥ 1`, is simple, then every group of order `p^a q^b`, with primes `p, q` (equal ones
allowed) and `a, b ≥ 0`, is solvable. -/
theorem burnside_deduction (quoted : PrimePowerClassTheorem.{u}) {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (a b : ℕ) (G : Type u) [Group G] (h : Nat.card G = p ^ a * q ^ b) :
    Group.IsSolvable G := by
  -- a counterexample of least order, among all orders `p^c q^d`
  by_contra hG
  have ex : ∃ n, ∃ (K : Type u) (_ : Group K) (c d : ℕ), Nat.card K = n ∧ n = p ^ c * q ^ d ∧
      ¬ Group.IsSolvable K := ⟨_, G, _, a, b, rfl, h, hG⟩
  classical
  obtain ⟨K, _, c, d, hKn, hn, hK⟩ := Nat.find_spec ex
  have hKc := hKn.trans hn
  have pos : p ^ c * q ^ d ≠ 0 := mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)
  have : Finite K := Nat.finite_of_card_ne_zero (hKc ▸ pos)
  have : IsSimpleGroup K := simple_of_minimal hK fun L _ hd hlt => by
    by_contra hL
    obtain ⟨m, n, hm, hn', e⟩ := exists_dvd_and_dvd_of_dvd_mul (hKc ▸ hd)
    obtain ⟨c', -, rfl⟩ := (Nat.dvd_prime_pow hp).1 hm
    obtain ⟨d', -, rfl⟩ := (Nat.dvd_prime_pow hq).1 hn'
    exact Nat.find_min ex (hKn ▸ hlt) ⟨L, _, c', d', rfl, e, hL⟩
  have hab : ¬ ∀ x y : K, x * y = y * x := fun e => hK (Group.isSolvable_of_comm e)
  -- both primes occur
  have hpq : p ≠ q := by
    rintro rfl
    exact hK (solvable_of_prime_pow hp (hKc.trans (pow_add _ _ _).symm))
  have hc : 1 ≤ c := by
    by_contra! h0
    exact hK (solvable_of_prime_pow hq (n := d) (by rw [hKc, Nat.lt_one_iff.1 h0]; simp))
  obtain ⟨k, C, hk, hC⟩ := exists_class hab hp hq hpq hc hKc
  exact quoted K q k hq hk ⟨C, hC⟩ inferInstance

end Arche.Lessons.GroupProofs.ExtensionsTransfer2.BurnsideDeduction
