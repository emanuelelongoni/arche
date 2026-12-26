import Arche.Lessons.Next.N3Equation.Resolvent
import Arche.Lessons.Next.N3Equation.SharedB
import Arche.Lessons.Next.N3Equation.SharedE

/-!
# Which way round do the roots go?

Certifies `x.fld.equation.two-values.solution`. The variables `x₁, x₂, x₃` have the numbers `0, 1, 2`,
and the cycles of length 3 are `finRotate 3` and its square.
-/

namespace Arche.Lessons.Next.N3Equation.TwoValues

open Polynomial Arche.Lessons.InverseGalois.Shared Resolvent
open MvPolynomial (rename)
open Equiv (Perm)

noncomputable section

/-- `P₁ = x₁²x₂ + x₂²x₃ + x₃²x₁`. -/
def P₁ (K : Type*) [CommRing K] : MvPolynomial (Fin 3) K :=
  .X 0 ^ 2 * .X 1 + .X 1 ^ 2 * .X 2 + .X 2 ^ 2 * .X 0

/-- `P₂ = x₂²x₁ + x₁²x₃ + x₃²x₂`. -/
def P₂ (K : Type*) [CommRing K] : MvPolynomial (Fin 3) K :=
  .X 1 ^ 2 * .X 0 + .X 0 ^ 2 * .X 2 + .X 2 ^ 2 * .X 1

/-! ### Step 1 -/

section Letters
variable {K : Type*} [Field K]

/-- If the variables move round, the terms of `P₁` move round. -/
theorem round : rename (finRotate 3) (P₁ K) = P₁ K := by
  have h0 : finRotate 3 0 = 1 := rfl
  have h1 : finRotate 3 1 = 2 := rfl
  have h2 : finRotate 3 2 = 0 := rfl
  simp only [P₁, map_add, map_mul, map_pow, MvPolynomial.rename_X, h0, h1, h2]
  ring

/-- The exchange of `x₁` and `x₂` carries `P₁` to `P₂`. -/
theorem exchange : rename (Equiv.swap (0 : Fin 3) 1) (P₁ K) = P₂ K := by
  have h2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  simp only [P₁, P₂, map_add, map_mul, map_pow, MvPolynomial.rename_X, Equiv.swap_apply_left,
    Equiv.swap_apply_right, h2]

/-- `P₂ ≠ P₁`: put `x₁ = x`, `x₂ = 1`, `x₃ = 0`. -/
theorem different : P₂ K ≠ P₁ K := by
  intro h
  have h := congrArg (MvPolynomial.aeval ![(X : K[X]), 1, 0]) h
  simp [P₁, P₂] at h
  have := congrArg natDegree h
  rw [natDegree_X, natDegree_X_pow] at this
  omega

/-- The other exchanges are products of this one with a cycle. -/
theorem six : ∀ π : Perm (Fin 3), (π = 1 ∨ π = finRotate 3 ∨ π = finRotate 3 ^ 2) ∨
    (π = Equiv.swap 0 1 ∨ π = Equiv.swap 0 1 * finRotate 3 ∨
      π = Equiv.swap 0 1 * finRotate 3 ^ 2) := by decide

theorem cycles {π : Perm (Fin 3)} (h : π = 1 ∨ π = finRotate 3 ∨ π = finRotate 3 ^ 2) :
    rename π (P₁ K) = P₁ K := by
  rcases h with rfl | rfl | rfl
  · exact rename_one _
  · exact round
  · rw [pow_two, rename_mul, round, round]

theorem exchanges {π : Perm (Fin 3)} (h : π = Equiv.swap 0 1 ∨ π = Equiv.swap 0 1 * finRotate 3 ∨
    π = Equiv.swap 0 1 * finRotate 3 ^ 2) : rename π (P₁ K) = P₂ K := by
  rcases h with rfl | rfl | rfl
  · exact exchange
  · rw [rename_mul, round, exchange]
  · rw [rename_mul, cycles (Or.inr (Or.inr rfl)), exchange]

/-- Part (a). -/
theorem part_a : ((keeps (P₁ K) : Subgroup (Perm (Fin 3))) : Set (Perm (Fin 3))) =
      {1, finRotate 3, finRotate 3 ^ 2} ∧
    ∀ π : Perm (Fin 3), π ∉ keeps (P₁ K) → rename π (P₁ K) = P₂ K := by
  refine ⟨Set.ext fun π => ⟨fun h => ?_, fun h => cycles h⟩, fun π h => ?_⟩
  · rcases six π with h' | h'
    · exact h'
    · exact absurd ((exchanges h').symm.trans h) different
  · rcases six π with h' | h'
    · exact absurd (cycles h') h
    · exact exchanges h'

/-- `P₁` and `P₂` are the different polynomials that arise from `P₁`. -/
theorem lists : Lists (P₁ K) ![P₁ K, P₂ K] where
  inj i j h := by
    have := different (K := K)
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  range := by
    ext P
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact ⟨1, rename_one _⟩
      · exact ⟨_, exchange⟩
    · rintro ⟨π, rfl⟩
      rcases six π with h | h
      · exact ⟨0, (cycles h).symm⟩
      · exact ⟨1, (exchanges h).symm⟩

end Letters

/-! ### Step 2 -/

section Values
variable {E : Type*} [Field E] {p q a b c : E}

/-- The relations between the roots and the coefficients. -/
theorem vieta (hf : (X ^ 3 + C p * X + C q : E[X]) = (X - C a) * (X - C b) * (X - C c)) :
    a + b + c = 0 ∧ a * b + a * c + b * c = p ∧ a * b * c = -q := by
  have e : (X - C a) * (X - C b) * (X - C c) =
      X ^ 3 - C (a + b + c) * X ^ 2 + C (a * b + a * c + b * c) * X - C (a * b * c) := by
    simp only [C_add, C_mul]; ring
  rw [e] at hf
  have h0 := congrArg (fun g : E[X] => g.coeff 0) hf
  have h1 := congrArg (fun g : E[X] => g.coeff 1) hf
  have h2 := congrArg (fun g : E[X] => g.coeff 2) hf
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h0 h1 h2
  norm_num at h0 h1 h2
  exact ⟨by linear_combination h2, h1.symm, by rw [h0, neg_neg]⟩

/-- The sum and the product of the two values. -/
theorem sum_product (s : a + b + c = 0) (t : a * b + a * c + b * c = p) (r : a * b * c = -q)
    {u v : E} (hu : u = a ^ 2 * b + b ^ 2 * c + c ^ 2 * a)
    (hv : v = b ^ 2 * a + a ^ 2 * c + c ^ 2 * b) :
    u + v = 3 * q ∧ u * v = 9 * q ^ 2 + p ^ 3 := by
  constructor
  · have : (a + b + c) * (a * b + a * c + b * c) = u + v + 3 * (a * b * c) := by rw [hu, hv]; ring
    rw [s, r] at this
    linear_combination -this
  · have out : u * v = a * b * c * (a ^ 3 + b ^ 3 + c ^ 3) +
        ((a * b) ^ 3 + (a * c) ^ 3 + (b * c) ^ 3) + 3 * (a * b * c) ^ 2 := by rw [hu, hv]; ring
    -- the sum of the cubes of the roots
    have cube (x : E) (hx : (x - a) * (x - b) * (x - c) = 0) : x ^ 3 = -p * x - q := by
      linear_combination hx + x ^ 2 * s - x * t + r
    have c3 : a ^ 3 + b ^ 3 + c ^ 3 = -3 * q := by
      rw [cube a (by ring), cube b (by ring), cube c (by ring)]
      linear_combination -p * s
    -- the sum of the cubes of the products
    have b2 : (a * b) * (a * c) + (a * b) * (b * c) + (a * c) * (b * c) = 0 := by
      linear_combination a * b * c * s
    have b3 : (a * b) * (a * c) * (b * c) = q ^ 2 := by
      linear_combination (a * b * c - q) * r
    have d3 : (a * b) ^ 3 + (a * c) ^ 3 + (b * c) ^ 3 = p ^ 3 + 3 * q ^ 2 := by
      rw [← t, ← b3]
      linear_combination -3 * (a * b + a * c + b * c) * b2
    rw [out, c3, d3, r]
    ring

end Values

/-- Part (b): the polynomial with the two values as roots. -/
theorem part_b {K E : Type*} [Field K] [Field E] [Algebra K E] (p q : K) (α : Fin 3 → E)
    (hf : (X ^ 3 + C p * X + C q : K[X]).map (algebraMap K E) = ∏ i, (X - C (α i))) :
    (X ^ 2 - C (3 * q) * X + C (9 * q ^ 2 + p ^ 3) : K[X]).map (algebraMap K E) =
      (X - C (MvPolynomial.aeval α (P₁ K))) * (X - C (MvPolynomial.aeval α (P₂ K))) := by
  rw [Fin.prod_univ_three] at hf
  obtain ⟨s, t, r⟩ := vieta (p := algebraMap K E p) (q := algebraMap K E q) (by simpa using hf)
  obtain ⟨h1, h2⟩ := sum_product s t r (u := MvPolynomial.aeval α (P₁ K))
    (v := MvPolynomial.aeval α (P₂ K)) (by simp [P₁]) (by simp [P₂])
  have e1 : algebraMap K E (3 * q) = MvPolynomial.aeval α (P₁ K) + MvPolynomial.aeval α (P₂ K) := by
    rw [h1, map_mul, map_ofNat]
  have e2 : algebraMap K E (9 * q ^ 2 + p ^ 3) =
      MvPolynomial.aeval α (P₁ K) * MvPolynomial.aeval α (P₂ K) := by
    rw [h2, map_add, map_mul, map_pow, map_pow, map_ofNat]
  rw [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C,
    map_C, e1, e2, C_add, C_mul]
  ring

/-! ### Step 3 -/

section Groups
variable {L : Type*} [Field L] [Algebra ℚ L]

/-- What holds for both cubics: the group is transitive, so 3 divides its order; the two values satisfy
the quadratic equation; and the theorem on the resolvent for `P₁`. -/
theorem cubic (p q : ℚ) (irr : Irreducible (X ^ 3 + C p * X + C q : ℚ[X]))
    [IsSplittingField ℚ L (X ^ 3 + C p * X + C q : ℚ[X])] {α : Fin 3 → L}
    (h : Roots (X ^ 3 + C p * X + C q : ℚ[X]) α) :
    3 ∣ Nat.card (group h) ∧
    (∃ u v : L, u + v = 3 * algebraMap ℚ L q ∧
      u * v = 9 * algebraMap ℚ L q ^ 2 + algebraMap ℚ L p ^ 3 ∧
      (group h ≤ keeps (P₁ ℚ) → u ∈ (algebraMap ℚ L).range) ∧
      (u ∈ (algebraMap ℚ L).range → v ≠ u → group h ≤ keeps (P₁ ℚ))) := by
  have mon : (X ^ 3 + C p * X + C q : ℚ[X]).Monic := by monicity!
  constructor
  · have : MulAction.IsPretransitive (group h) (Fin 3) := ⟨fun i j => by
      obtain ⟨σ, hs⟩ :=
        (Arche.Lessons.InverseGalois.Discriminant.irreducible_iff h mon irr.separable).mp irr i j
      exact ⟨⟨_, σ, rfl⟩, h.inj ((acts h σ i).trans hs)⟩⟩
    exact SharedE.dvd_card
  · have fac := factorisation h mon irr.separable
    rw [Fin.prod_univ_three] at fac
    obtain ⟨s, t, r⟩ := vieta (p := algebraMap ℚ L p) (q := algebraMap ℚ L q) (by simpa using fac)
    obtain ⟨h1, h2⟩ := sum_product s t r (u := MvPolynomial.aeval α (P₁ ℚ))
      (v := MvPolynomial.aeval α (P₂ ℚ)) (by simp [P₁]) (by simp [P₂])
    obtain ⟨-, -, -, hb, -⟩ := Resolvent.main _ mon (by compute_degree!) α h (P₁ ℚ) _ lists
    refine ⟨_, _, h1, h2, fun le => ((hb 0).1 fun σ hσ => le hσ).1, fun hu ne σ hσ => ?_⟩
    refine (hb 0).2 hu (fun i hi => ?_) σ hσ
    fin_cases i
    · rfl
    · exact absurd hi ne

/-- Only `±1` and `±7` can be rational roots, and none is one. -/
theorem irr7 : Irreducible (X ^ 3 + C (-7) * X + C 7 : ℚ[X]) := by
  have := SharedB.irreducible_cubic (-7) 7 (by
    intro n h7
    have h1 : n ≤ 7 := Int.le_of_dvd (by norm_num) h7
    have h2 : -n ≤ 7 := Int.le_of_dvd (by norm_num) (by simpa using h7)
    have h3 : -7 ≤ n := by omega
    interval_cases n <;> revert h7 <;> decide)
  exact_mod_cast this

/-- The group of the first cubic. -/
theorem first {f : ℚ[X]} (hf : f = X ^ 3 + C (-7) * X + C 7) [IsSplittingField ℚ L f]
    {α : Fin 3 → L} (h : Roots f α) :
    (group h : Set (Perm (Fin 3))) = {1, finRotate 3, finRotate 3 ^ 2} := by
  have : CharZero L := algebraRat.charZero L
  subst hf
  obtain ⟨dv, u, v, h1, h2, -, h4⟩ := cubic (-7) 7 irr7 h
  rw [map_ofNat] at h1 h2
  rw [map_neg, map_ofNat] at h2
  -- `(y - 7)(y - 14)`
  have hu : (u - 7) * (u - 14) = 0 := by linear_combination u * h1 - h2
  have ne : v ≠ u := by
    rintro rfl
    have : (49 : L) = 0 := by linear_combination 4 * h2 - (2 * v + 21) * h1
    norm_num at this
  have le := h4 (by
    rcases mul_eq_zero.mp hu with h | h
    · exact ⟨7, by rw [map_ofNat]; linear_combination -h⟩
    · exact ⟨14, by rw [map_ofNat]; linear_combination -h⟩) ne
  have k3 : Nat.card (keeps (P₁ ℚ)) = 3 := by
    rw [← SetLike.coe_sort_coe, part_a.1, Nat.card_coe_set_eq]
    exact Set.ncard_eq_three.mpr ⟨_, _, _, by decide, by decide, by decide, rfl⟩
  rw [Subgroup.eq_of_le_of_card_ge le (by rw [k3]; exact Nat.le_of_dvd Nat.card_pos dv), part_a.1]

/-- Only `±1` and `±5` can be rational roots, and none is one. -/
theorem irr5 : Irreducible (X ^ 3 + C (-7) * X + C 5 : ℚ[X]) := by
  have := SharedB.irreducible_cubic (-7) 5 (by
    intro n h7
    have h1 : n ≤ 5 := Int.le_of_dvd (by norm_num) h7
    have h2 : -n ≤ 5 := Int.le_of_dvd (by norm_num) (by simpa using h7)
    have h3 : -5 ≤ n := by omega
    interval_cases n <;> revert h7 <;> decide)
  exact_mod_cast this

/-- The group of the second cubic. -/
theorem second {f : ℚ[X]} (hf : f = X ^ 3 + C (-7) * X + C 5) [IsSplittingField ℚ L f]
    {α : Fin 3 → L} (h : Roots f α) : group h = ⊤ := by
  subst hf
  obtain ⟨dv, u, v, h1, h2, h3, -⟩ := cubic (-7) 5 irr5 h
  rw [map_ofNat] at h1 h2
  rw [map_neg, map_ofNat] at h2
  -- `y² - 15y - 118` has no rational root
  have no : ¬ group h ≤ keeps (P₁ ℚ) := by
    intro le
    obtain ⟨y, rfl⟩ := h3 le
    have hy : y ^ 2 - 15 * y - 118 = 0 := by
      apply (algebraMap ℚ L).injective
      simp only [map_sub, map_mul, map_pow, map_ofNat, map_zero]
      linear_combination algebraMap ℚ L y * h1 - h2
    have sq : IsSquare ((697 : ℕ) : ℚ) := ⟨2 * y - 15, by push_cast; linear_combination -4 * hy⟩
    rw [Rat.isSquare_natCast_iff] at sq
    obtain ⟨m, hm⟩ := sq
    have : m < 27 := by nlinarith
    interval_cases m <;> omega
  -- an element of order 2
  obtain ⟨π, hπ, hn⟩ := not_le_iff_exists_mem_notMem.mp no
  have o : orderOf π = 2 := by
    rcases six π with h' | h'
    · exact absurd (cycles h') hn
    · refine orderOf_eq_prime ?_ ?_ <;> rcases h' with rfl | rfl | rfl <;> decide
  have dv2 : 2 ∣ Nat.card (group h) := o ▸ Subgroup.orderOf_dvd_natCard _ hπ
  have c6 : Nat.card (Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]; rfl
  refine Subgroup.eq_top_of_le_card _ ?_
  rw [c6]
  exact Nat.le_of_dvd Nat.card_pos (by omega)

end Groups

/-- `x.fld.equation.two-values.solution`. (a) Exactly the identity and the two cycles of length 3 keep
`P₁`, and the other permutations carry it to `P₂`, which is different. (b) The values of `P₁` and `P₂`
at the roots of `x³ + px + q` are the roots of `y² - 3qy + 9q² + p³`. (c) The group of `x³ - 7x + 7`
consists of the identity and the two cycles, and that of `x³ - 7x + 5` of all six permutations. -/
theorem main :
    -- (a)
    (∀ (K : Type*) [Field K],
      (∀ π : Perm (Fin 3), rename π (P₁ K) = P₁ K ↔
        π = 1 ∨ π = finRotate 3 ∨ π = finRotate 3 ^ 2) ∧
      P₂ K ≠ P₁ K ∧ ∀ π : Perm (Fin 3), rename π (P₁ K) ≠ P₁ K → rename π (P₁ K) = P₂ K) ∧
    -- (b)
    (∀ (K E : Type*) [Field K] [Field E] [Algebra K E] (p q : K) (α : Fin 3 → E),
      (X ^ 3 + C p * X + C q : K[X]).map (algebraMap K E) = ∏ i, (X - C (α i)) →
      (X ^ 2 - C (3 * q) * X + C (9 * q ^ 2 + p ^ 3) : K[X]).map (algebraMap K E) =
        (X - C (MvPolynomial.aeval α (P₁ K))) * (X - C (MvPolynomial.aeval α (P₂ K)))) ∧
    -- (c)
    (∀ (L : Type*) [Field L] [Algebra ℚ L] [IsSplittingField ℚ L (X ^ 3 - 7 * X + 7 : ℚ[X])],
      Nat.card (L ≃ₐ[ℚ] L) = 3 ∧
      ∀ (α : Fin 3 → L) (h : Roots (X ^ 3 - 7 * X + 7 : ℚ[X]) α),
        (group h : Set (Perm (Fin 3))) = {1, finRotate 3, finRotate 3 ^ 2}) ∧
    (∀ (L : Type*) [Field L] [Algebra ℚ L] [IsSplittingField ℚ L (X ^ 3 - 7 * X + 5 : ℚ[X])],
      Nat.card (L ≃ₐ[ℚ] L) = 6 ∧
      ∀ (α : Fin 3 → L) (h : Roots (X ^ 3 - 7 * X + 5 : ℚ[X]) α), group h = ⊤) := by
  have e7 : (X ^ 3 - 7 * X + 7 : ℚ[X]) = X ^ 3 + C (-7) * X + C 7 := by
    rw [C_neg, map_ofNat]; ring
  have e5 : (X ^ 3 - 7 * X + 5 : ℚ[X]) = X ^ 3 + C (-7) * X + C 5 := by
    rw [C_neg, map_ofNat, map_ofNat]; ring
  refine ⟨fun K _ => ⟨fun π => Set.ext_iff.mp (part_a (K := K)).1 π, different,
    fun π => part_a.2 π⟩, fun K E _ _ _ p q α => part_b p q α,
    fun L _ _ _ => ⟨?_, fun α h => first e7 h⟩, fun L _ _ _ => ⟨?_, fun α h => second e5 h⟩⟩
  · obtain ⟨α, h⟩ := numbering (L := L) (X ^ 3 - 7 * X + 7 : ℚ[X]) (e7 ▸ irr7.separable) (n := 3)
      (by compute_degree!)
    rw [Nat.card_congr (groupEquiv h).toEquiv, ← SetLike.coe_sort_coe, first e7 h,
      Nat.card_coe_set_eq]
    exact Set.ncard_eq_three.mpr ⟨_, _, _, by decide, by decide, by decide, rfl⟩
  · obtain ⟨α, h⟩ := numbering (L := L) (X ^ 3 - 7 * X + 5 : ℚ[X]) (e5 ▸ irr5.separable) (n := 3)
      (by compute_degree!)
    rw [Nat.card_congr (groupEquiv h).toEquiv, second e5 h, Subgroup.card_top,
      Nat.card_eq_fintype_card, Fintype.card_perm]
    rfl

end

end Arche.Lessons.Next.N3Equation.TwoValues
