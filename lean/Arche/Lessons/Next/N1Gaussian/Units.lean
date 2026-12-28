import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.RingTheory.IntegralDomain
import Arche.Lessons.Next.N1Gaussian.Power

/-!
# The units of the Gaussian integers modulo a prime number

Certificates for `x.ring.gauss.count-by-power.solution` and `x.ring.gauss.cyclic-units.solution`.
-/

namespace Arche.Lessons.Next.N1Gaussian.Units

open Worlds Power

variable {p : ℕ}

/-- The norm `x² + y²` on the quotient; it is multiplicative. -/
noncomputable def norm : R p →* ZMod p where
  toFun r := (E.symm r).1 ^ 2 + (E.symm r).2 ^ 2
  map_one' := by rw [← el_one, E_symm]; simp
  map_mul' r s := by
    obtain ⟨x, y, rfl⟩ := exists_el r
    obtain ⟨u, v, rfl⟩ := exists_el s
    rw [el_mul, E_symm, E_symm, E_symm]
    ring

theorem norm_el (x y : ZMod p) : norm (el x y) = x ^ 2 + y ^ 2 := by
  change (E.symm (el x y)).1 ^ 2 + (E.symm (el x y)).2 ^ 2 = _
  rw [E_symm]

/-- Step 1: the norm as a homomorphism of the groups of units. -/
noncomputable def N : (R p)ˣ →* (ZMod p)ˣ := Units.map norm

theorem N_val (u : (R p)ˣ) : (N u : ZMod p) = norm (u : R p) := rfl

section
variable [hp : Fact p.Prime]

/-- Step 1: the units of norm `1` are roots of `X^(p+1) - 1`, so there are at most `p + 1`. -/
theorem card_ker_le (h : p % 4 = 3) : Nat.card (N (p := p)).ker ≤ p + 1 := by
  let _ : Field (R p) := (isField h).toField
  have le : (N (p := p)).ker ≤ rootsOfUnity (p + 1) (R p) := by
    intro u hu
    rw [mem_rootsOfUnity']
    obtain ⟨x, y, e⟩ := exists_el (u : R p)
    have n := congrArg Units.val (MonoidHom.mem_ker.mp hu)
    rw [N_val, e, norm_el, Units.val_one] at n
    rw [e, pow_succ_mod h, n, map_one]
  exact (Subgroup.card_le_of_le le).trans (card_rootsOfUnity (R p) (p + 1))

/-- Step 2: two upper bounds with the product `p² - 1` are both equalities. -/
theorem bounds (h : p % 4 = 3) :
    Nat.card (N (p := p)).ker = p + 1 ∧ Function.Surjective (N (p := p)) := by
  have two := hp.out.two_le
  have a := card_ker_le h
  have cu : Nat.card (ZMod p)ˣ = p - 1 := by rw [Nat.card_units, Nat.card_zmod]
  have b : Nat.card (N (p := p)).range ≤ p - 1 := cu ▸ Subgroup.card_le_card_group _
  have m := (N (p := p)).ker.card_mul_index
  rw [Subgroup.index_ker, card_units_field h] at m
  have f : p ^ 2 - 1 = (p + 1) * (p - 1) := by simpa using Nat.sq_sub_sq p 1
  rw [f] at m
  have ea : Nat.card (N (p := p)).ker = p + 1 := by
    by_contra ne
    have lt : Nat.card (N (p := p)).ker < p + 1 := lt_of_le_of_ne a ne
    have := Nat.mul_lt_mul_of_lt_of_le lt b (by omega)
    omega
  refine ⟨ea, ?_⟩
  rw [ea] at m
  have eb := Nat.eq_of_mul_eq_mul_left (by omega) m
  exact MonoidHom.range_eq_top.mp (Subgroup.eq_top_of_card_eq _ (eb.trans cu.symm))

/-- Step 2: a solution of `x² + y² = c` with `c ≠ 0` is a unit of norm `c`. -/
noncomputable def solutions (h : p % 4 = 3) (c : (ZMod p)ˣ) :
    {v : ZMod p × ZMod p // v.1 ^ 2 + v.2 ^ 2 = c} ≃ (N (p := p)) ⁻¹' {c} := by
  let _ : Field (R p) := (isField h).toField
  refine Equiv.ofBijective (fun v => ⟨Units.mk0 (el v.1.1 v.1.2) ?_, ?_⟩) ⟨?_, ?_⟩
  · intro z
    have n := v.2
    have z' := z.trans el_zero.symm
    rw [el_inj] at z'
    rw [z'.1, z'.2] at n
    exact c.ne_zero (by rw [← n]; simp)
  · exact Units.ext ((norm_el _ _).trans v.2)
  · intro v w e
    have e' := congrArg (fun u => ((u.1 : (R p)ˣ) : R p)) e
    have e'' := el_inj.mp e'
    exact Subtype.ext (Prod.ext e''.1 e''.2)
  · rintro ⟨u, hu⟩
    obtain ⟨x, y, e⟩ := exists_el (u : R p)
    have n := congrArg Units.val hu
    rw [N_val, e, norm_el] at n
    exact ⟨⟨(x, y), n⟩, Subtype.ext (Units.ext e.symm)⟩

/-- Step 2: units with the same norm differ by a factor of norm `1`, so each value `c ≠ 0` is attained
`p + 1` times. -/
theorem card_solutions (h : p % 4 = 3) {c : ZMod p} (hc : c ≠ 0) :
    Nat.card {v : ZMod p × ZMod p // v.1 ^ 2 + v.2 ^ 2 = c} = p + 1 := by
  obtain ⟨u, hu⟩ := (bounds h).2 (Units.mk0 c hc)
  have e := Nat.card_congr (solutions h (Units.mk0 c hc))
  rw [Units.val_mk0] at e
  rw [e, ← hu, Nat.card_congr (N.fiberEquivKer u), (bounds h).1]

/-- Step 3: `p²` pairs in all, and `(p - 1)(p + 1)` of them have `c ≠ 0`. -/
theorem card_zero (h : p % 4 = 3) :
    Nat.card {v : ZMod p × ZMod p // v.1 ^ 2 + v.2 ^ 2 = 0} = 1 := by
  classical
  have two := hp.out.two_le
  have total := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (ZMod p × ZMod p)))
    (t := Finset.univ) (f := fun v => v.1 ^ 2 + v.2 ^ 2) (fun _ _ => Finset.mem_univ _)
  have fib (c : ZMod p) : (Finset.univ.filter fun v : ZMod p × ZMod p => v.1 ^ 2 + v.2 ^ 2 = c).card =
      Nat.card {v : ZMod p × ZMod p // v.1 ^ 2 + v.2 ^ 2 = c} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [fib] at total
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)),
    Finset.sum_congr rfl (fun c hc => card_solutions h (Finset.ne_of_mem_erase hc)),
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Finset.card_univ, Fintype.card_prod, ZMod.card, smul_eq_mul] at total
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [Nat.add_sub_cancel] at total
  linarith

end

/-- `x.ring.gauss.count-by-power.solution`, parts (a), (b), (c) and the lists for `p = 3`. -/
theorem count_by_power :
    (∀ (p : ℕ) [Fact p.Prime], p % 4 = 3 →
      (∃ f : (R p)ˣ →* (ZMod p)ˣ,
        (∀ (u : (R p)ˣ) (x y : ZMod p), (u : R p) = ι x + ι y * I → (f u : ZMod p) = x ^ 2 + y ^ 2) ∧
        Nat.card {u : (R p)ˣ // f u = 1} ≤ p + 1) ∧
      (∀ c : ZMod p, c ≠ 0 →
        Nat.card {v : ZMod p × ZMod p // v.1 ^ 2 + v.2 ^ 2 = c} = p + 1) ∧
      (∀ v : ZMod p × ZMod p, v.1 ^ 2 + v.2 ^ 2 = 0 ↔ v = (0, 0))) ∧
    (∀ v : ZMod 3 × ZMod 3, v.1 ^ 2 + v.2 ^ 2 = 1 ↔ v ∈ ({(0, 1), (0, -1), (1, 0), (-1, 0)} : Finset _)) ∧
    (∀ v : ZMod 3 × ZMod 3, v.1 ^ 2 + v.2 ^ 2 = 2 ↔
      v ∈ ({(1, 1), (1, -1), (-1, 1), (-1, -1)} : Finset _)) ∧
    ({(0, 1), (0, -1), (1, 0), (-1, 0)} : Finset (ZMod 3 × ZMod 3)).card = 4 ∧
    ({(1, 1), (1, -1), (-1, 1), (-1, -1)} : Finset (ZMod 3 × ZMod 3)).card = 4 ∧
    (∀ v : ZMod 3 × ZMod 3, v.1 ^ 2 + v.2 ^ 2 = 0 ↔ v = (0, 0)) := by
  refine ⟨fun p _ h => ⟨⟨N, fun u x y e => ?_, card_ker_le h⟩, fun c => card_solutions h, fun v => ?_⟩,
    by decide, by decide, by decide, by decide, by decide⟩
  · rw [N_val, e]
    exact norm_el x y
  · constructor
    · intro hv
      have := (Nat.card_eq_one_iff_unique.mp (card_zero h)).1
      exact congrArg Subtype.val (Subsingleton.elim
        (⟨v, hv⟩ : {v : ZMod p × ZMod p // v.1 ^ 2 + v.2 ^ 2 = 0}) ⟨(0, 0), by simp⟩)
    · rintro rfl
      simp

/-! ### Cyclic groups of units -/

/-- Step 1, `p = 2`: the group has the two elements `1` and `i`. -/
theorem cyclic_two : IsCyclic (R 2)ˣ := isCyclic_of_prime_card (p := 2) card_units_two

variable [hp : Fact p.Prime]

/-- Step 1, `p ≡ 3` modulo `4`: the units of a finite field. -/
theorem cyclic_three (h : p % 4 = 3) : IsCyclic (R p)ˣ := by
  let _ : Field (R p) := (isField h).toField
  exact (inferInstance : IsCyclic (R p)ˣ)

/-- Step 2: four elements with square `1` in the product. -/
theorem not_cyclic_one (h : p % 4 = 1) : ¬ IsCyclic (R p)ˣ := by
  classical
  intro c
  obtain ⟨a, ha⟩ := exists_root h
  obtain ⟨φ, -⟩ := splits h a ha
  let e : (R p)ˣ ≃* (ZMod p)ˣ × (ZMod p)ˣ := (Units.mapEquiv φ.toMulEquiv).trans MulEquiv.prodUnits
  have : IsCyclic ((ZMod p)ˣ × (ZMod p)ˣ) := isCyclic_of_surjective e e.surjective
  have le := IsCyclic.card_pow_eq_one_le (α := (ZMod p)ˣ × (ZMod p)ˣ) (n := 2) (by decide)
  have : Fact (2 < p) := ⟨by have := hp.out.two_le; omega⟩
  have ne : (1 : (ZMod p)ˣ) ≠ -1 := by
    intro e
    exact ZMod.neg_one_ne_one (n := p) (by simpa using (congrArg Units.val e).symm)
  let S : Finset ((ZMod p)ˣ × (ZMod p)ˣ) := {(1, 1), (1, -1), (-1, 1), (-1, -1)}
  have card : S.card = 4 := by
    simp [S, Finset.card_insert_of_notMem, Prod.ext_iff, ne, ne.symm]
  have sub : S ⊆ Finset.univ.filter fun u => u ^ 2 = 1 := by
    intro u hu
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases hu with rfl | rfl | rfl | rfl <;> simp [Prod.ext_iff]
  have := (Finset.card_le_card sub).trans le
  omega

omit hp

/-- `1 + i` as a unit modulo `3`; the inverse is `2 + i`. -/
def g : (R 3)ˣ := Units.mkOfMulEqOne (1 + I) (2 + I) three_worlds.2.2.1

theorem three_zero : (3 : R 3) = 0 := by exact_mod_cast CharP.cast_eq_zero (R 3) 3

/-- Step 3: `(1 + i)² = 2i = -i`. -/
theorem g_two : (1 + I : R 3) ^ 2 = -I := by
  linear_combination I_sq (p := 3) + I * three_zero

/-- Step 3: `(1 + i)⁴ = (-i)² = -1`. -/
theorem g_four : (1 + I : R 3) ^ 4 = -1 := by
  rw [show 4 = 2 * 2 from rfl, pow_mul, g_two, neg_sq, I_sq]

/-- Step 3: `(1 + i)⁶ = (-i)³ = i`. -/
theorem g_six : (1 + I : R 3) ^ 6 = I := by
  rw [show 6 = 2 * 3 from rfl, pow_mul, g_two]
  linear_combination -I * I_sq (p := 3)

theorem neg_one_ne : (-1 : R 3) ≠ 1 := by
  intro h
  have : (ι (-1) : R 3) = ι 1 := by rw [map_neg, map_one, h]
  exact absurd (ι_injective this) (by decide)

theorem card_three : Nat.card (R 3)ˣ = 8 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  simpa using card_units_field (p := 3) rfl

/-- Step 3: the order divides `8` and does not divide `4`. -/
theorem order_g : orderOf g = 8 := by
  have d : orderOf g ∣ 2 ^ 3 := by simpa [card_three] using orderOf_dvd_natCard g
  have n : ¬ orderOf g ∣ 2 ^ 2 := by
    rw [orderOf_dvd_iff_pow_eq_one]
    intro e
    exact neg_one_ne (g_four.symm.trans (congrArg Units.val e))
  simpa using Nat.eq_prime_pow_of_dvd_least_prime_pow Nat.prime_two n d

/-- `x.ring.gauss.cyclic-units.solution`, parts (a) and (b). -/
theorem cyclic_units :
    (∀ (p : ℕ) [Fact p.Prime], IsCyclic (R p)ˣ ↔ p = 2 ∨ p % 4 = 3) ∧
    ∃ u : (R 3)ˣ, (u : R 3) = 1 + I ∧ Nat.card (R 3)ˣ = 8 ∧ (∀ v, v ∈ Subgroup.zpowers u) ∧
      (1 + I : R 3) ^ 6 = I ∧ ∀ n : ℕ, (1 + I : R 3) ^ n = I ↔ n % 8 = 6 := by
  refine ⟨fun p hp => ⟨fun c => ?_, ?_⟩, g, rfl, card_three, fun v => ?_, g_six, fun n => ?_⟩
  · rcases hp.out.eq_two_or_odd with h | h
    · exact Or.inl h
    · by_cases h1 : p % 4 = 1
      · exact absurd c (not_cyclic_one h1)
      · exact Or.inr (by omega)
  · rintro (rfl | h)
    · exact cyclic_two
    · exact cyclic_three h
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have t : Subgroup.zpowers g = ⊤ := Subgroup.eq_top_of_card_eq _ (by
      rw [Nat.card_zpowers, order_g, card_three])
    rw [t]
    exact Subgroup.mem_top v
  · have e : (1 + I : R 3) ^ n = I ↔ g ^ n = g ^ 6 := by
      rw [Units.ext_iff]
      change _ ↔ (1 + I : R 3) ^ n = (1 + I) ^ 6
      rw [g_six]
    rw [e, pow_eq_pow_iff_modEq, order_g]
    rfl

end Arche.Lessons.Next.N1Gaussian.Units
