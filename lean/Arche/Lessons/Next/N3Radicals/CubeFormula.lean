import Arche.Lessons.Next.N3Radicals.Cardano
import Arche.Lessons.Next.N3Radicals.SharedA
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Two cubics and nine sums

Certifies `x.fld.radical.cube-formula.solution` with the certified `fld.radical.cardano`.
Here `√-3` is `√3 * I`, and `ω` is the number `(-1 + √-3)/2` of `SharedA`.
-/

namespace Arche.Lessons.Next.N3Radicals.CubeFormula

open Polynomial SharedA
open Complex (I)

/-- The formula of Cardano over `ℂ`: two numbers with the right product and the right sum of cubes
give all three roots. -/
theorem formula (p q U V : ℂ) (hp : U * V = -p / 3) (hs : U ^ 3 + V ^ 3 = -q) :
    (X ^ 3 + C p * X + C q : ℂ[X]) =
      (X - C (U + V)) * (X - C (ω ^ 2 * U + ω * V)) * (X - C (ω * U + ω ^ 2 * V)) := by
  let f : ℂ[X] := X ^ 3 + C p * X + C q
  have mon : f.Monic := by unfold f; monicity!
  have deg : f.natDegree = 3 := by unfold f; compute_degree!
  have spl := IsAlgClosed.splits f
  have card : f.roots.card = 3 := by rw [splits_iff_card_roots.mp spl, deg]
  obtain ⟨x₁, x₂, x₃, hr⟩ := Multiset.card_eq_three.mp card
  have hf : f = (X - C x₁) * (X - C x₂) * (X - C x₃) := by
    have := spl.eq_prod_roots_of_monic mon
    rw [hr] at this
    simpa [mul_assoc] using this
  obtain ⟨-, -, -, b⟩ := Cardano.main (K := ℂ) (L := ℂ) (by norm_num) ω p q omega_eq x₁ x₂ x₃
    (by simpa using hf) ω p q _ _ rfl rfl rfl rfl rfl
  obtain ⟨e, he⟩ := b U V hp (by
    have m : U ^ 3 * V ^ 3 = -(p ^ 3 / 27) := by rw [← mul_pow, hp]; ring
    rw [show q = -(U ^ 3 + V ^ 3) by rw [hs, neg_neg],
      show p ^ 3 / 27 = -(U ^ 3 * V ^ 3) by rw [m, neg_neg]]
    simp only [map_neg, map_add, map_mul]; ring)
  have perm := Equiv.prod_comp e fun i => X - C (![x₁, x₂, x₃] i)
  have h (i : Fin 3) : ![x₁, x₂, x₃] (e i) =
      ![U + V, ω ^ 2 * U + ω * V, ω * U + ω ^ 2 * V] i := (congrFun he i).symm
  simp only [h, Fin.prod_univ_three] at perm
  exact hf.trans perm.symm

/-- The roots as numbers. -/
theorem roots (p q U V : ℂ) (hp : U * V = -p / 3) (hs : U ^ 3 + V ^ 3 = -q) (x : ℂ) :
    x ^ 3 + p * x + q = 0 ↔ x = U + V ∨ x = ω ^ 2 * U + ω * V ∨ x = ω * U + ω ^ 2 * V := by
  have := congrArg (eval x) (formula p q U V hp hs)
  simp only [eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_C] at this
  rw [this, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero, or_assoc]

/-! ### Step 3: the nine pairs -/

/-- The pairs of a cube root of 8 and a cube root of 1. -/
def pairs : Set (ℂ × ℂ) := {P | P.1 ^ 3 = 8 ∧ P.2 ^ 3 = 1}

/-- The pair `(2ωʲ, ωᵏ)`. -/
noncomputable def pair (j : Fin 3 × Fin 3) : ℂ × ℂ := (2 * ω ^ (j.1 : ℕ), ω ^ (j.2 : ℕ))

theorem pair_injective : Function.Injective pair := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have h1 : ω ^ (a : ℕ) = ω ^ (c : ℕ) := mul_left_cancel₀ two_ne_zero h1
  exact Prod.ext (Fin.ext (omega_prim.pow_inj a.2 c.2 h1)) (Fin.ext (omega_prim.pow_inj b.2 d.2 h2))

theorem pairs_eq : pairs = Set.range pair := by
  ext ⟨U, V⟩
  constructor
  · rintro ⟨hU, hV⟩
    obtain ⟨j, hj⟩ := Cardano.cube_roots omega_eq (a := U) (b := 2)
      (by rw [show U ^ 3 = 8 from hU]; norm_num)
    obtain ⟨k, hk⟩ := Cardano.cube_roots omega_eq (a := V) (b := 1)
      (by rw [show V ^ 3 = 1 from hV]; norm_num)
    exact ⟨(j, k), Prod.ext (by rw [hj]; exact mul_comm _ _) (by rw [hk]; exact (mul_one _).symm)⟩
  · rintro ⟨⟨j, k⟩, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    constructor
    · change (2 * ω ^ (j : ℕ)) ^ 3 = 8
      rw [mul_pow, ← pow_mul, mul_comm (j : ℕ), pow_mul, omega_cube, one_pow]; norm_num
    · change (ω ^ (k : ℕ)) ^ 3 = 1
      rw [← pow_mul, mul_comm, pow_mul, omega_cube, one_pow]

/-- `(U + V)³ = 3UV(U + V) + U³ + V³`, so `U + V` is a root of `x³ - 3UVx - 9`. -/
theorem sum_root {P : ℂ × ℂ} (h : P ∈ pairs) :
    (P.1 + P.2) ^ 3 - 3 * (P.1 * P.2) * (P.1 + P.2) - 9 = 0 := by
  obtain ⟨h1, h2⟩ := h
  linear_combination h1 + h2

/-- A number is a root of only one of the three equations. -/
theorem only_one {x c d : ℂ} (hc : x ^ 3 - 3 * c * x - 9 = 0) (hd : x ^ 3 - 3 * d * x - 9 = 0) :
    c = d := by
  have x0 : x ≠ 0 := fun h => by rw [h] at hc; norm_num at hc
  have : 3 * x * (c - d) = 0 := by linear_combination hd - hc
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (mul_ne_zero three_ne_zero x0))

/-- The sum solves the equation of (a) exactly if the product is 2. -/
theorem solves {P : ℂ × ℂ} (h : P ∈ pairs) :
    (P.1 + P.2) ^ 3 - 6 * (P.1 + P.2) - 9 = 0 ↔ P.1 * P.2 = 2 := by
  constructor
  · intro e
    exact only_one (sum_root h) (by linear_combination e)
  · intro e
    have := sum_root h
    rw [e] at this
    linear_combination this

/-- The nine sums are different. -/
theorem sums_injective : Set.InjOn (fun P : ℂ × ℂ => P.1 + P.2) pairs := by
  rintro P hP R hR (e : P.1 + P.2 = R.1 + R.2)
  have h := sum_root hP
  rw [e] at h
  have prod := only_one h (sum_root hR)
  have : (P.1 - R.1) * (P.1 - R.2) = 0 := by linear_combination P.1 * e - prod
  rcases mul_eq_zero.mp this with h1 | h1
  · have h1 := sub_eq_zero.mp h1
    exact Prod.ext h1 (by linear_combination e - h1)
  · have h1 := sub_eq_zero.mp h1
    have := hP.1
    rw [h1, hR.2] at this
    norm_num at this

theorem products (P : ℂ × ℂ) (h : P ∈ pairs) :
    P.1 * P.2 = 2 ∨ P.1 * P.2 = 2 * ω ∨ P.1 * P.2 = 2 * ω ^ 2 := by
  obtain ⟨k, hk⟩ := Cardano.cube_roots omega_eq (a := P.1 * P.2) (b := 2)
    (by rw [mul_pow, h.1, h.2]; norm_num)
  rw [hk]
  fin_cases k
  · left; simp
  · right; left; simp [mul_comm]
  · right; right; simp [mul_comm]

theorem card_pairs : pairs.ncard = 9 := by
  rw [pairs_eq, ← Set.image_univ, Set.ncard_image_of_injective _ pair_injective, Set.ncard_univ]
  simp

theorem card_solutions :
    {P ∈ pairs | (P.1 + P.2) ^ 3 - 6 * (P.1 + P.2) - 9 = 0}.ncard = 3 := by
  have e : {P ∈ pairs | (P.1 + P.2) ^ 3 - 6 * (P.1 + P.2) - 9 = 0} =
      pair '' (Finset.univ.filter fun j : Fin 3 × Fin 3 => 3 ∣ (j.1 : ℕ) + (j.2 : ℕ)) := by
    ext P
    have key (j : Fin 3 × Fin 3) :
        (pair j).1 * (pair j).2 = 2 ↔ 3 ∣ (j.1 : ℕ) + (j.2 : ℕ) := by
      rw [← omega_prim.pow_eq_one_iff_dvd, pow_add]
      change 2 * ω ^ (j.1 : ℕ) * ω ^ (j.2 : ℕ) = 2 ↔ _
      rw [mul_assoc]
      exact mul_eq_left₀ two_ne_zero
    constructor
    · rintro ⟨hP, h⟩
      have h := (solves hP).mp h
      obtain ⟨j, rfl⟩ := pairs_eq ▸ hP
      exact ⟨j, by simpa using (key j).mp h, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      have hP : pair j ∈ pairs := pairs_eq ▸ ⟨j, rfl⟩
      exact ⟨hP, (solves hP).mpr ((key j).mpr (by simpa using hj))⟩
  rw [e, Set.ncard_image_of_injective _ pair_injective, Set.ncard_coe_finset]
  decide

/-- For each of the three products `2c` the sums are all roots of `x³ - 6cx - 9`. -/
theorem sums_eq {c : ℂ} (hc : c ^ 3 = 1) :
    {x | ∃ P ∈ pairs, P.1 * P.2 = 2 * c ∧ x = P.1 + P.2} = {x | x ^ 3 - 6 * c * x - 9 = 0} := by
  ext x
  constructor
  · rintro ⟨P, hP, h, rfl⟩
    have := sum_root hP
    rw [h] at this
    change (P.1 + P.2) ^ 3 - 6 * c * (P.1 + P.2) - 9 = 0
    linear_combination this
  · intro (h : x ^ 3 - 6 * c * x - 9 = 0)
    have w3 := omega_cube
    have mem (U V : ℂ) (hU : U ^ 3 = 8) (hV : V ^ 3 = 1) (hUV : U * V = 2 * c) (e : x = U + V) :
        ∃ P ∈ pairs, P.1 * P.2 = 2 * c ∧ x = P.1 + P.2 := ⟨(U, V), ⟨hU, hV⟩, hUV, e⟩
    rcases (roots (-6 * c) (-9) 2 c (by ring) (by rw [hc]; norm_num) x).mp
      (by linear_combination h) with e | e | e
    · exact mem _ _ (by norm_num) hc rfl e
    · exact mem _ _ (by linear_combination 8 * (ω ^ 3 + 1) * w3)
        (by rw [mul_pow, hc, w3, one_mul]) (by linear_combination 2 * c * w3) e
    · exact mem _ _ (by linear_combination 8 * w3)
        (by rw [mul_pow, hc]; linear_combination (ω ^ 3 + 1) * w3)
        (by linear_combination 2 * c * w3) e

/-- `x.fld.radical.cube-formula.solution`. In (c), `pairs` is the set of the pairs `(U, V)` with
`U³ = 8` and `V³ = 1`, the cube roots that belong to (a). -/
theorem main :
    -- (a): the numbers `U³` and `V³`, and the three roots
    ((X ^ 2 - C 9 * X + C 8 : ℂ[X]) = (X - C (2 ^ 3)) * (X - C (1 ^ 3)) ∧
      (X ^ 3 - C 6 * X - C 9 : ℂ[X]) =
        (X - C 3) * (X - C ((-3 + (√3 : ℝ) * I) / 2)) * (X - C ((-3 - (√3 : ℝ) * I) / 2))) ∧
    -- (b)
    ((2 + I) ^ 3 = 2 + 11 * I ∧
      (X ^ 2 - C 4 * X + C 125 : ℂ[X]) = (X - C ((2 + I) ^ 3)) * (X - C ((2 - I) ^ 3)) ∧
      (X ^ 3 - C 15 * X - C 4 : ℂ[X]) =
        (X - C 4) * (X - C (-2 + ((√3 : ℝ) : ℂ))) * (X - C (-2 - ((√3 : ℝ) : ℂ)))) ∧
    -- (c): three cube roots `U`, three cube roots `V`, nine different sums, three of them solve (a)
    ({U : ℂ | U ^ 3 = 8}.ncard = 3 ∧ {V : ℂ | V ^ 3 = 1}.ncard = 3 ∧ pairs.ncard = 9 ∧
      Set.InjOn (fun P : ℂ × ℂ => P.1 + P.2) pairs ∧
      {P ∈ pairs | (P.1 + P.2) ^ 3 - 6 * (P.1 + P.2) - 9 = 0}.ncard = 3 ∧
      (∀ P ∈ pairs, (P.1 + P.2) ^ 3 - 6 * (P.1 + P.2) - 9 = 0 ↔ P.1 * P.2 = 2) ∧
      -- the other sums are the roots of the two other equations
      {x | ∃ P ∈ pairs, (P.1 + P.2) ^ 3 - 6 * (P.1 + P.2) - 9 ≠ 0 ∧ x = P.1 + P.2} =
        {x | x ^ 3 - 6 * ω * x - 9 = 0} ∪ {x | x ^ 3 - 6 * ω ^ 2 * x - 9 = 0} ∧
      ∀ c : ℂ, c ^ 3 = 1 → {x | ∃ P ∈ pairs, P.1 * P.2 = 2 * c ∧ x = P.1 + P.2} =
        {x | x ^ 3 - 6 * c * x - 9 = 0}) := by
  have h3 := sqrt3
  have hI := Complex.I_sq
  have cube : (2 + I) ^ 3 = 2 + 11 * I := by linear_combination (6 + I) * hI
  have cube' : (2 - I) ^ 3 = 2 - 11 * I := by linear_combination (6 - I) * hI
  have w : ω = (-1 + (√3 : ℝ) * I) / 2 := rfl
  have ncard3 (b : ℂ) (hb : b ≠ 0) : {U : ℂ | U ^ 3 = b ^ 3}.ncard = 3 := by
    have e : {U : ℂ | U ^ 3 = b ^ 3} = (fun k : Fin 3 => ω ^ (k : ℕ) * b) '' Set.univ := by
      ext U
      constructor
      · intro h
        obtain ⟨k, hk⟩ := Cardano.cube_roots omega_eq h
        exact ⟨k, trivial, hk.symm⟩
      · rintro ⟨k, -, rfl⟩
        change (ω ^ (k : ℕ) * b) ^ 3 = b ^ 3
        rw [mul_pow, ← pow_mul, mul_comm (k : ℕ), pow_mul, omega_cube, one_pow, one_mul]
    rw [e, Set.ncard_image_of_injective, Set.ncard_univ, Nat.card_fin]
    exact fun a c h => Fin.ext (omega_prim.pow_inj a.2 c.2 (mul_right_cancel₀ hb h))
  refine ⟨⟨?_, ?_⟩, ⟨cube, ?_, ?_⟩, ?_, ?_, card_pairs, sums_injective, card_solutions,
    fun P => solves, ?_, fun c => sums_eq⟩
  · rw [show (8 : ℂ) = 2 ^ 3 * 1 ^ 3 by norm_num, show (9 : ℂ) = 2 ^ 3 + 1 ^ 3 by norm_num]
    simp only [map_add, map_mul]; ring
  · have h := formula (-6) (-9) 2 1 (by norm_num) (by norm_num)
    rw [show ω ^ 2 * 2 + ω * 1 = (-3 - (√3 : ℝ) * I) / 2 by rw [omega_sq, w]; ring,
      show ω * 2 + ω ^ 2 * 1 = (-3 + (√3 : ℝ) * I) / 2 by rw [omega_sq, w]; ring,
      show (2 : ℂ) + 1 = 3 by norm_num] at h
    simp only [map_neg] at h
    linear_combination h
  · rw [cube, cube', show (4 : ℂ) = (2 + 11 * I) + (2 - 11 * I) by ring,
      show (125 : ℂ) = (2 + 11 * I) * (2 - 11 * I) by linear_combination 121 * hI]
    simp only [map_add, map_sub, map_mul]; ring
  · have h := formula (-15) (-4) (2 + I) (2 - I) (by linear_combination -hI)
      (by rw [cube, cube']; ring)
    rw [show ω ^ 2 * (2 + I) + ω * (2 - I) = -2 + (√3 : ℝ) by
        rw [omega_sq, w]; linear_combination -((√3 : ℝ) : ℂ) * hI,
      show ω * (2 + I) + ω ^ 2 * (2 - I) = -2 - (√3 : ℝ) by
        rw [omega_sq, w]; linear_combination ((√3 : ℝ) : ℂ) * hI,
      show (2 + I) + (2 - I) = 4 by ring] at h
    simp only [map_neg] at h
    linear_combination h
  · rw [show (8 : ℂ) = 2 ^ 3 by norm_num]; exact ncard3 2 two_ne_zero
  · have := ncard3 1 one_ne_zero
    rwa [one_pow] at this
  · rw [← sums_eq omega_cube, ← sums_eq (c := ω ^ 2)
      (by linear_combination (ω ^ 3 + 1) * omega_cube)]
    ext x
    constructor
    · rintro ⟨P, hP, ne, rfl⟩
      rcases products P hP with h | h | h
      · exact (ne ((solves hP).mpr h)).elim
      · exact Or.inl ⟨P, hP, h, rfl⟩
      · exact Or.inr ⟨P, hP, h, rfl⟩
    · have two (c : ℂ) (hc : c ≠ 1) (h : ∃ P ∈ pairs, P.1 * P.2 = 2 * c ∧ x = P.1 + P.2) :
          ∃ P ∈ pairs, (P.1 + P.2) ^ 3 - 6 * (P.1 + P.2) - 9 ≠ 0 ∧ x = P.1 + P.2 := by
        obtain ⟨P, hP, h, e⟩ := h
        refine ⟨P, hP, fun h' => hc ?_, e⟩
        have := (solves hP).mp h'
        linear_combination 1 / 2 * this - 1 / 2 * h
      rintro (h | h)
      · exact two ω (omega_prim.ne_one (by norm_num)) h
      · exact two (ω ^ 2) (omega_prim.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)) h

end Arche.Lessons.Next.N3Radicals.CubeFormula
