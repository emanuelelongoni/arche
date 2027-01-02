import Arche.Lessons.Next.N3Equation.OtherRoots
import Arche.Lessons.Next.N3Equation.SharedB

/-!
# A table with three rows

Certifies `x.fld.equation.table.solution`. The rows are lists `Fin 3 → E`.
-/

namespace Arche.Lessons.Next.N3Equation.Table

open Polynomial IntermediateField Module SharedB
open Equiv (Perm)

variable {E : Type*} [Field E] [Algebra ℚ E]

/-- The six differences of two different roots. -/
def differences (a b c : E) : List E := [a - b, b - c, c - a, b - a, c - b, a - c]

section Roots
variable {a b c : E} (hf : (X ^ 3 - C 7 * X + C 7 : E[X]) = (X - C a) * (X - C b) * (X - C c))
include hf

omit [Algebra ℚ E] in
theorem eval_eq (x : E) : x ^ 3 - 7 * x + 7 = (x - a) * (x - b) * (x - c) := by
  have := congrArg (eval x) hf
  simpa using this

/-- The relations between the roots and the coefficients. -/
theorem vieta : a + b + c = 0 ∧ a * b + a * c + b * c = -7 ∧ a * b * c = -7 := by
  have : CharZero E := algebraRat.charZero E
  have h0 := eval_eq hf 0
  have h1 := eval_eq hf 1
  have h2 := eval_eq hf (-1)
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (h1 + h2) / 2 - h0
  · linear_combination (h2 - h1) / 2
  · linear_combination h0

/-- Step 1. The sum, the sum of the products and the product of the three differences, and the
discriminant of `y³ - 21y - e`. -/
theorem step1 (d₁ d₂ d₃ : E) (h1 : d₁ = a - b) (h2 : d₂ = b - c) (h3 : d₃ = c - a) :
    d₁ + d₂ + d₃ = 0 ∧ d₁ * d₂ + d₁ * d₃ + d₂ * d₃ = -21 ∧ (d₁ * d₂ * d₃) ^ 2 = 49 ∧
      ((d₁ - d₂) * (d₁ - d₃) * (d₂ - d₃)) ^ 2 = 35721 := by
  have : CharZero E := algebraRat.charZero E
  obtain ⟨s, t, u⟩ := vieta hf
  have s0 : d₁ + d₂ + d₃ = 0 := by rw [h1, h2, h3]; ring
  have sq : a ^ 2 + b ^ 2 + c ^ 2 = 14 := by linear_combination (a + b + c) * s - 2 * t
  have sq' : d₁ ^ 2 + d₂ ^ 2 + d₃ ^ 2 = 42 := by
    rw [h1, h2, h3]
    linear_combination 2 * sq - 2 * t
  have t' : d₁ * d₂ + d₁ * d₃ + d₂ * d₃ = -21 := by
    linear_combination ((d₁ + d₂ + d₃) * s0 - sq') / 2
  -- the discriminant of the cubic with the roots `x, y, -x-y`
  have D (x y z : E) (h : x + y + z = 0) : ((x - y) * (x - z) * (y - z)) ^ 2 =
      -4 * (x * y + x * z + y * z) ^ 3 - 27 * (-(x * y * z)) ^ 2 := by
    rw [show z = -x - y by linear_combination h]
    exact Arche.Lessons.Galois.Cubics.universal x y
  have e2 : (d₁ * d₂ * d₃) ^ 2 = 49 := by
    have := D a b c s
    rw [t, u] at this
    rw [h1, h2, h3]
    linear_combination this
  refine ⟨s0, t', e2, ?_⟩
  rw [D _ _ _ s0, t']
  linear_combination -27 * e2

/-- Part (a). -/
theorem part_a : (differences a b c).Nodup ∧
    ((X ^ 3 - C 21 * X) ^ 2 - C 49 : E[X]) =
      ((differences a b c).map fun d => X - C d).prod := by
  have : CharZero E := algebraRat.charZero E
  obtain ⟨s, t, e2, D⟩ := step1 hf (a - b) (b - c) (c - a) rfl rfl rfl
  obtain ⟨d₁, h1⟩ : ∃ d, d = a - b := ⟨_, rfl⟩
  obtain ⟨d₂, h2⟩ : ∃ d, d = b - c := ⟨_, rfl⟩
  obtain ⟨d₃, h3⟩ : ∃ d, d = c - a := ⟨_, rfl⟩
  have hd : differences a b c = [d₁, d₂, d₃, -d₁, -d₂, -d₃] := by
    simp [differences, h1, h2, h3]
  rw [← h1, ← h2, ← h3] at s t e2 D
  rw [hd]
  set e := d₁ * d₂ * d₃ with he
  have e0 : e ≠ 0 := fun h => by norm_num [h] at e2
  -- `d₁, d₂, d₃` are roots of `y³ - 21y - e`, and their negatives of `y³ - 21y + e`
  have P (y : E) : y ^ 3 - 21 * y - e = (y - d₁) * (y - d₂) * (y - d₃) := by
    linear_combination -y ^ 2 * s * (-1) - y * t + he
  have r1 : d₁ ^ 3 - 21 * d₁ = e := by linear_combination P d₁
  have r2 : d₂ ^ 3 - 21 * d₂ = e := by linear_combination P d₂
  have r3 : d₃ ^ 3 - 21 * d₃ = e := by linear_combination P d₃
  have opp {x y : E} (hx : x ^ 3 - 21 * x = e) (hy : y ^ 3 - 21 * y = e) : x ≠ -y := fun h =>
    e0 (by rw [h] at hx; linear_combination (-hx - hy) / 2)
  have D0 : (d₁ - d₂) * (d₁ - d₃) * (d₂ - d₃) ≠ 0 := fun h => by norm_num [h] at D
  have n12 : d₁ ≠ d₂ := fun h => D0 (by rw [h]; ring)
  have n13 : d₁ ≠ d₃ := fun h => D0 (by rw [h]; ring)
  have n23 : d₂ ≠ d₃ := fun h => D0 (by rw [h]; ring)
  constructor
  · simp [n12, n13, n23, opp r1 r1, opp r1 r2, opp r1 r3, opp r2 r1, opp r2 r2, opp r2 r3,
      opp r3 r1, opp r3 r2, opp r3 r3]
  · have s' : C d₁ + C d₂ + C d₃ = 0 := by rw [← C_add, ← C_add, s, C_0]
    have t' : C d₁ * C d₂ + C d₁ * C d₃ + C d₂ * C d₃ = -C 21 := by
      simp only [← C_mul, ← C_add, ← C_neg, t]
    have e' : (C d₁ * C d₂ * C d₃) ^ 2 = C 49 := by simp only [← C_mul, ← C_pow, ← he, e2]
    have f1 : (X - C d₁) * (X - C d₂) * (X - C d₃) = X ^ 3 - C 21 * X - C d₁ * C d₂ * C d₃ := by
      linear_combination -X ^ 2 * s' + X * t'
    have f2 : (X - C (-d₁)) * (X - C (-d₂)) * (X - C (-d₃)) =
        X ^ 3 - C 21 * X + C d₁ * C d₂ * C d₃ := by
      simp only [C_neg]
      linear_combination X ^ 2 * s' + X * t'
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    linear_combination -((X - C (-d₁)) * (X - C (-d₂)) * (X - C (-d₃))) * f1 -
      (X ^ 3 - C 21 * X - C d₁ * C d₂ * C d₃) * f2 + e'

/-- The three roots are different. -/
theorem roots_injective : Function.Injective ![a, b, c] := by
  have h := (part_a hf).1
  have : CharZero E := algebraRat.charZero E
  obtain ⟨-, -, e2, -⟩ := step1 hf (a - b) (b - c) (c - a) rfl rfl rfl
  have h1 : a ≠ b := fun h => by norm_num [h] at e2
  have h2 : b ≠ c := fun h => by norm_num [h] at e2
  have h3 : a ≠ c := fun h => by norm_num [h] at e2
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

/-- Step 2. The minimal polynomial of `V = a - b` is `y³ - 21y - e` with `e = 7` or `e = -7`, and its
roots are `a - b`, `b - c`, `c - a`. -/
theorem minimal : ∃ e : ℚ, (e = 7 ∨ e = -7) ∧
    minpoly ℚ (a - b) = X ^ 3 - C 21 * X - C e ∧
    {V' : E | aeval V' (minpoly ℚ (a - b)) = 0} = {a - b, b - c, c - a} := by
  obtain ⟨s, t, e2, -⟩ := step1 hf (a - b) (b - c) (c - a) rfl rfl rfl
  obtain ⟨e, he, hE⟩ : ∃ e : ℚ, (e = 7 ∨ e = -7) ∧
      algebraMap ℚ E e = (a - b) * (b - c) * (c - a) := by
    have : ((a - b) * (b - c) * (c - a) - 7) * ((a - b) * (b - c) * (c - a) + 7) = 0 := by
      linear_combination e2
    rcases mul_eq_zero.mp this with h | h
    · exact ⟨7, Or.inl rfl, by rw [map_ofNat]; linear_combination -h⟩
    · exact ⟨-7, Or.inr rfl, by rw [map_neg, map_ofNat]; linear_combination -h⟩
  have ev (y : E) : aeval y (X ^ 3 - C 21 * X - C e) =
      (y - (a - b)) * (y - (b - c)) * (y - (c - a)) := by
    simp only [map_sub, map_mul, map_pow, aeval_X, aeval_C, map_ofNat, hE]
    linear_combination -y * t
  have irr : Irreducible (X ^ 3 - C 21 * X - C e : ℚ[X]) := by
    have no (q : ℤ) (hq : q = 7 ∨ q = -7) (n : ℤ) (h : n ∣ q) : n ^ 3 + (-21) * n + q ≠ 0 := by
      have h7 : n ∣ 7 := by rcases hq with rfl | rfl <;> simpa using h
      have h1 : n ≤ 7 := Int.le_of_dvd (by norm_num) h7
      have h2 : -n ≤ 7 := Int.le_of_dvd (by norm_num) (by simpa using h7)
      have h3 : -7 ≤ n := by omega
      rcases hq with rfl | rfl <;> interval_cases n <;> revert h7 <;> decide
    rcases he with rfl | rfl
    · have := irreducible_cubic (-21) (-7) (no _ (Or.inr rfl))
      convert this using 1
      push_cast
      simp only [C_neg]
      ring
    · have := irreducible_cubic (-21) 7 (no _ (Or.inl rfl))
      convert this using 1
      push_cast
      simp only [C_neg]
      ring
  have m := (minpoly.eq_of_irreducible_of_monic irr (by rw [ev, sub_self, zero_mul, zero_mul])
    (by monicity!)).symm
  refine ⟨e, he, m, Set.ext fun y => ?_⟩
  rw [Set.mem_ofPred_eq, m, ev, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero,
    or_assoc]
  rfl

theorem integral : IsIntegral ℚ (a - b) := by
  obtain ⟨e, -, m, -⟩ := minimal hf
  exact ⟨X ^ 3 - C 21 * X - C e, by monicity!, m ▸ minpoly.aeval ℚ (a - b)⟩

/-- The roots lie in `ℚ(V)`, because `c = 21 / (V² - 7)`. -/
theorem mem_field (i : Fin 3) : ![a, b, c] i ∈ ℚ⟮a - b⟯ := by
  have : CharZero E := algebraRat.charZero E
  obtain ⟨s, t, u⟩ := vieta hf
  have q (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : E) ∈ ℚ⟮a - b⟯ := by
    simpa only [map_ofNat] using (ℚ⟮a - b⟯).algebraMap_mem ofNat(n)
  have mV := mem_adjoin_simple_self ℚ (a - b)
  have key : c * ((a - b) ^ 2 - 7) = 21 := by
    have hc : c ^ 3 - 7 * c + 7 = 0 := by rw [eval_eq hf c, sub_self, mul_zero]
    linear_combination c * (a + b - c) * s - 4 * u + hc
  have mc : c ∈ ℚ⟮a - b⟯ := by
    have n0 : (a - b) ^ 2 - 7 ≠ 0 := fun h => by norm_num [h] at key
    rw [eq_div_of_mul_eq n0 key]
    exact div_mem (q 21) (sub_mem (pow_mem mV 2) (q 7))
  fin_cases i
  · change a ∈ _
    have h := div_mem (sub_mem mV mc) (q 2)
    rwa [show (a - b - c) / 2 = a by linear_combination -s / 2] at h
  · change b ∈ _
    have h := div_mem (sub_mem (neg_mem mV) mc) (q 2)
    rwa [show (-(a - b) - c) / 2 = b by linear_combination -s / 2] at h
  · exact mc

/-- The table for an expression `V = Σ cᵢαᵢ` for which `ℚ(V)` contains the roots and the minimal
polynomial has three roots. -/
theorem rows {V : E} (hV : IsIntegral ℚ V) (k : Fin 3 → ℚ) (hk : V = ∑ i, k i • ![a, b, c] i)
    (n3 : {V' : E | aeval V' (minpoly ℚ V) = 0}.ncard = 3)
    (A : Fin 3 → ℚ[X]) (hA : ∀ i, aeval V (A i) = ![a, b, c] i) :
    Nat.card (Aut ℚ V) = 3 ∧
    group ℚ V ![a, b, c] = {1, finRotate 3, finRotate 3 ^ 2} ∧
    {r : Fin 3 → E | ∃ V', aeval V' (minpoly ℚ V) = 0 ∧ r = fun i => aeval V' (A i)} =
      {![a, b, c], ![b, c, a], ![c, a, b]} := by
  have inj := roots_injective hf
  have hr (x : E) : aeval x (X ^ 3 - C 7 * X + C 7 : ℚ[X]) = 0 ↔ x ∈ Set.range ![a, b, c] := by
    have : aeval x (X ^ 3 - C 7 * X + C 7 : ℚ[X]) = x ^ 3 - 7 * x + 7 := by simp
    rw [this, eval_eq hf, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero]
    simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.mem_union,
      Set.mem_singleton_iff, or_assoc]
  have g3 := ncard_group hV A hA k hk inj _ hr
  rw [n3] at g3
  have g := three _ (one_mem V ![a, b, c]) (fun _ h _ h' => mul_mem h h') g3
  refine ⟨(card_aut hV A hA k hk inj _ hr).trans g3, g, ?_⟩
  rw [SharedB.table hV A hA k hk inj _ hr, g, Set.image_insert_eq, Set.image_insert_eq,
    Set.image_singleton]
  have e1 : ![a, b, c] ∘ ⇑(1 : Perm (Fin 3)) = ![a, b, c] := rfl
  have e2 : ![a, b, c] ∘ ⇑(finRotate 3) = ![b, c, a] := by
    funext i; fin_cases i <;> rfl
  have e3 : ![a, b, c] ∘ ⇑(finRotate 3 ^ 2) = ![c, a, b] := by
    funext i; fin_cases i <;> rfl
  rw [e1, e2, e3]

/-- Step 2. The table for `V = a - b`. -/
theorem rows_difference (A : Fin 3 → ℚ[X]) (hA : ∀ i, aeval (a - b) (A i) = ![a, b, c] i) :
    Nat.card (Aut ℚ (a - b)) = 3 ∧
    group ℚ (a - b) ![a, b, c] = {1, finRotate 3, finRotate 3 ^ 2} ∧
    {r : Fin 3 → E | ∃ V', aeval V' (minpoly ℚ (a - b)) = 0 ∧ r = fun i => aeval V' (A i)} =
      {![a, b, c], ![b, c, a], ![c, a, b]} := by
  refine rows hf (integral hf) ![1, -1, 0] ?_ ?_ A hA
  · rw [Fin.sum_univ_three]
    change a - b = (1 : ℚ) • a + (-1 : ℚ) • b + (0 : ℚ) • c
    rw [one_smul, neg_one_smul, zero_smul, add_zero, sub_eq_add_neg]
  · obtain ⟨e, -, -, roots⟩ := minimal hf
    have nd := (part_a hf).1
    simp only [differences, List.nodup_cons, List.mem_cons, not_or] at nd
    rw [roots]
    exact Set.ncard_eq_three.mpr ⟨_, _, _, nd.1.1, nd.1.2.1, nd.2.1.1, rfl⟩

/-- The three roots are different, one by one. -/
theorem roots_ne : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have inj := roots_injective hf
  exact ⟨inj.ne (by decide : (0 : Fin 3) ≠ 1), inj.ne (by decide : (0 : Fin 3) ≠ 2),
    inj.ne (by decide : (1 : Fin 3) ≠ 2)⟩

/-- Step 3. The sum is `-c`, and `ℚ(c)` contains the other two roots, because 49 is a square. -/
theorem mem_field_sum (i : Fin 3) : ![a, b, c] i ∈ ℚ⟮a + b⟯ := by
  obtain ⟨s, -, -⟩ := vieta hf
  obtain ⟨hab, hac, hbc⟩ := roots_ne hf
  have rt (x : E) (hx : (x - a) * (x - b) * (x - c) = 0) :
      aeval x (X ^ 3 + C (-7) * X + C 7 : ℚ[X]) = 0 := by
    rw [← eval_eq hf] at hx
    simp only [map_add, map_mul, map_pow, aeval_X, map_neg, map_ofNat]
    linear_combination hx
  have irr : Irreducible (X ^ 3 + C (-7) * X + C 7 : ℚ[X]) := by
    have := irreducible_cubic (-7) 7 (by
      intro n h7
      have h1 : n ≤ 7 := Int.le_of_dvd (by norm_num) h7
      have h2 : -n ≤ 7 := Int.le_of_dvd (by norm_num) (by simpa using h7)
      have h3 : -7 ≤ n := by omega
      interval_cases n <;> revert h7 <;> decide)
    exact_mod_cast this
  have h := ((OtherRoots.other_roots (K := ℚ) two_ne_zero (-7) 7 c a b hac.symm hbc.symm hab
    (rt c (by ring)) (rt a (by ring)) (rt b (by ring)) _ _ rfl rfl).2.2 irr).mpr
    ⟨7, by norm_num⟩
  have e : ℚ⟮a + b⟯ = ℚ⟮c⟯ := by
    rw [show a + b = -c by linear_combination s]
    apply le_antisymm <;> rw [adjoin_simple_le_iff]
    · exact neg_mem (mem_adjoin_simple_self ℚ c)
    · simpa using neg_mem (mem_adjoin_simple_self ℚ (-c))
  rw [e]
  fin_cases i
  exacts [h.1, h.2, mem_adjoin_simple_self ℚ c]

/-- The minimal polynomial of `a + b` is `y³ - 7y - 7`, with the roots `-a`, `-b`, `-c`. -/
theorem minimal_sum : minpoly ℚ (a + b) = X ^ 3 - C 7 * X - C 7 ∧
    {V' : E | aeval V' (minpoly ℚ (a + b)) = 0} = {-a, -b, -c} := by
  obtain ⟨s, -, -⟩ := vieta hf
  have ev (y : E) : aeval y (X ^ 3 - C 7 * X - C 7 : ℚ[X]) = (y + a) * (y + b) * (y + c) := by
    simp only [map_sub, map_mul, map_pow, aeval_X, map_ofNat]
    linear_combination -eval_eq hf (-y)
  have irr : Irreducible (X ^ 3 - C 7 * X - C 7 : ℚ[X]) := by
    have := irreducible_cubic (-7) (-7) (by
      intro n h
      have h7 : n ∣ 7 := by simpa using h
      have h1 : n ≤ 7 := Int.le_of_dvd (by norm_num) h7
      have h2 : -n ≤ 7 := Int.le_of_dvd (by norm_num) (by simpa using h7)
      have h3 : -7 ≤ n := by omega
      interval_cases n <;> revert h7 <;> decide)
    convert this using 1
    push_cast
    simp only [C_neg]
    ring
  have m := (minpoly.eq_of_irreducible_of_monic irr
    (by rw [ev, show a + b + c = 0 from s, mul_zero]) (by monicity!)).symm
  refine ⟨m, Set.ext fun y => ?_⟩
  rw [Set.mem_ofPred_eq, m, ev, mul_eq_zero, mul_eq_zero, add_eq_zero_iff_eq_neg,
    add_eq_zero_iff_eq_neg, add_eq_zero_iff_eq_neg, or_assoc]
  rfl

theorem integral_sum : IsIntegral ℚ (a + b) :=
  ⟨X ^ 3 - C 7 * X - C 7, by monicity!, (minimal_sum hf).1 ▸ minpoly.aeval ℚ (a + b)⟩

/-- Step 3. The table for `a + b`. -/
theorem rows_sum (A : Fin 3 → ℚ[X]) (hA : ∀ i, aeval (a + b) (A i) = ![a, b, c] i) :
    {r : Fin 3 → E | ∃ V', aeval V' (minpoly ℚ (a + b)) = 0 ∧ r = fun i => aeval V' (A i)} =
      {![a, b, c], ![b, c, a], ![c, a, b]} := by
  refine (rows hf (integral_sum hf) ![1, 1, 0] ?_ ?_ A hA).2.2
  · rw [Fin.sum_univ_three]
    change a + b = (1 : ℚ) • a + (1 : ℚ) • b + (0 : ℚ) • c
    rw [one_smul, one_smul, zero_smul, add_zero]
  · obtain ⟨hab, hac, hbc⟩ := roots_ne hf
    rw [(minimal_sum hf).2]
    exact Set.ncard_eq_three.mpr ⟨_, _, _, neg_injective.ne hab, neg_injective.ne hac,
      neg_injective.ne hbc, rfl⟩

/-- The sums of two different roots are `-a`, `-b`, `-c`. -/
theorem sums : (Set.range fun π : Perm (Fin 3) => ![a, b, c] (π 0) + ![a, b, c] (π 1)) =
    {-a, -b, -c} := by
  obtain ⟨s, -, -⟩ := vieta hf
  have key (π : Perm (Fin 3)) : ![a, b, c] (π 0) + ![a, b, c] (π 1) = -![a, b, c] (π 2) := by
    have h := Equiv.sum_comp π ![a, b, c]
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at h
    change _ = a + b + c at h
    linear_combination h + s
  ext y
  constructor
  · rintro ⟨π, rfl⟩
    change ![a, b, c] (π 0) + ![a, b, c] (π 1) ∈ _
    rw [key]
    generalize π 2 = i
    fin_cases i <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨Equiv.swap 0 2, key _⟩
    · exact ⟨Equiv.swap 1 2, key _⟩
    · exact ⟨1, key _⟩

end Roots

/-- A value of a polynomial at `V` lies in `ℚ(V)`. -/
theorem aeval_mem (V : E) (A : ℚ[X]) : aeval V A ∈ ℚ⟮V⟯ :=
  algebra_adjoin_le_adjoin ℚ _ (aeval_mem_adjoin_singleton ℚ V)

theorem exists_poly {V x : E} (hV : IsIntegral ℚ V) (hx : x ∈ ℚ⟮V⟯) : ∃ P : ℚ[X], aeval V P = x := by
  rw [← mem_toSubalgebra, adjoin_simple_toSubalgebra_of_isAlgebraic hV.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at hx
  exact hx

/-- Step 3 for `x³ - 2`. The sum of two roots is the third one with the opposite sign, but
`D = -108` is not a square, so neither of the two is a polynomial in the sum. -/
theorem cube_two {x y z : E} (hg : (X ^ 3 - C 2 : E[X]) = (X - C x) * (X - C y) * (X - C z)) :
    x + y = -z ∧ x ∉ ℚ⟮x + y⟯ ∧ y ∉ ℚ⟮x + y⟯ := by
  have : CharZero E := algebraRat.charZero E
  have ev (t : E) : t ^ 3 - 2 = (t - x) * (t - y) * (t - z) := by
    simpa using congrArg (eval t) hg
  have s : x + y + z = 0 := by linear_combination (ev 1 + ev (-1)) / 2 - ev 0
  have t : x * y + x * z + y * z = 0 := by linear_combination (ev (-1) - ev 1) / 2
  have u : x * y * z = 2 := by linear_combination ev 0
  have ne {x y z : E} (s : x + y + z = 0) (t : x * y + x * z + y * z = 0) (u : x * y * z = 2) :
      x ≠ y := by
    rintro rfl
    have hx : x ^ 2 = 0 := by linear_combination (2 * x * s - t) / 3
    have : x = 0 := pow_eq_zero_iff two_ne_zero |>.mp hx
    rw [this] at u
    norm_num at u
  have hxy := ne s t u
  have hxz : x ≠ z := ne (z := y) (by linear_combination s) (by linear_combination t)
    (by linear_combination u)
  have hyz : y ≠ z := ne (z := x) (by linear_combination s) (by linear_combination t)
    (by linear_combination u)
  have rt (w : E) (hw : (w - x) * (w - y) * (w - z) = 0) :
      aeval w (X ^ 3 + C 0 * X + C (-2) : ℚ[X]) = 0 := by
    rw [← ev] at hw
    simp only [map_add, map_mul, map_pow, aeval_X, map_neg, map_ofNat, map_zero]
    linear_combination hw
  have irr : Irreducible (X ^ 3 + C 0 * X + C (-2) : ℚ[X]) := by
    have := irreducible_cubic 0 (-2) (by
      intro n h
      have h7 : n ∣ 2 := by simpa using h
      have h1 : n ≤ 2 := Int.le_of_dvd (by norm_num) h7
      have h2 : -n ≤ 2 := Int.le_of_dvd (by norm_num) (by simpa using h7)
      have h3 : -2 ≤ n := by omega
      interval_cases n <;> revert h7 <;> decide)
    exact_mod_cast this
  have h := (OtherRoots.other_roots (K := ℚ) two_ne_zero 0 (-2) z x y hxz.symm hyz.symm hxy
    (rt z (by ring)) (rt x (by ring)) (rt y (by ring)) _ _ rfl rfl).2.2 irr
  have no : ¬ (x ∈ ℚ⟮z⟯ ∧ y ∈ ℚ⟮z⟯) := by
    rw [h]
    rintro ⟨d, hd⟩
    nlinarith [mul_self_nonneg d]
  have e : ℚ⟮x + y⟯ = ℚ⟮z⟯ := by
    rw [show x + y = -z by linear_combination s]
    apply le_antisymm <;> rw [adjoin_simple_le_iff]
    · exact neg_mem (mem_adjoin_simple_self ℚ z)
    · simpa using neg_mem (mem_adjoin_simple_self ℚ (-z))
  have mz := mem_adjoin_simple_self ℚ z
  refine ⟨by linear_combination s, fun hx => no ?_, fun hy => no ?_⟩
  · rw [e] at hx
    exact ⟨hx, (show y = -x - z by linear_combination s) ▸ sub_mem (neg_mem hx) mz⟩
  · rw [e] at hy
    exact ⟨(show x = -y - z by linear_combination s) ▸ sub_mem (neg_mem hy) mz, hy⟩

/-- `x.fld.equation.table.solution`, for the roots `a, b, c` of `x³ - 7x + 7` in any field over `ℚ`.
(a) The six differences are different, and they are the roots of `(y³ - 21y)² - 49`. (b) The minimal
polynomial of `V = a - b` has degree 3, `ℚ(V)` contains the roots, the group has three elements, and
the rows of the table are `a, b, c` and `b, c, a` and `c, a, b`. (c) `a + b = -c`, and the sums of two
different roots have only the three values `-a, -b, -c`. All the same `ℚ(a + b)` contains the roots,
and the polynomials in `a + b` give the same three rows. For the roots `x, y, z` of `x³ - 2` the sum
`x + y` is `-z`, and neither `x` nor `y` is a polynomial in it. -/
theorem table_three_rows (a b c : E)
    (hf : (X ^ 3 - C 7 * X + C 7 : E[X]) = (X - C a) * (X - C b) * (X - C c)) :
    ((differences a b c).Nodup ∧
      ((X ^ 3 - C 21 * X) ^ 2 - C 49 : E[X]) =
        ((differences a b c).map fun d => X - C d).prod) ∧
    ((minpoly ℚ (a - b)).natDegree = 3 ∧
      ℚ⟮a - b⟯ = adjoin ℚ {a, b, c} ∧
      Nat.card (Aut ℚ (a - b)) = 3 ∧
      group ℚ (a - b) ![a, b, c] = {1, finRotate 3, finRotate 3 ^ 2} ∧
      (∃ A : Fin 3 → ℚ[X], ∀ i, aeval (a - b) (A i) = ![a, b, c] i) ∧
      (∀ A : Fin 3 → ℚ[X], (∀ i, aeval (a - b) (A i) = ![a, b, c] i) →
        {r : Fin 3 → E | ∃ V', aeval V' (minpoly ℚ (a - b)) = 0 ∧ r = fun i => aeval V' (A i)} =
          {![a, b, c], ![b, c, a], ![c, a, b]}) ∧
      ({![a, b, c], ![b, c, a], ![c, a, b]} : Set (Fin 3 → E)).ncard = 3) ∧
    (a + b = -c ∧
      (Set.range fun π : Perm (Fin 3) => ![a, b, c] (π 0) + ![a, b, c] (π 1)) = {-a, -b, -c} ∧
      ({-a, -b, -c} : Set E).ncard = 3 ∧
      ℚ⟮a + b⟯ = adjoin ℚ {a, b, c} ∧
      (∃ A : Fin 3 → ℚ[X], ∀ i, aeval (a + b) (A i) = ![a, b, c] i) ∧
      (∀ A : Fin 3 → ℚ[X], (∀ i, aeval (a + b) (A i) = ![a, b, c] i) →
        {r : Fin 3 → E | ∃ V', aeval V' (minpoly ℚ (a + b)) = 0 ∧ r = fun i => aeval V' (A i)} =
          {![a, b, c], ![b, c, a], ![c, a, b]}) ∧
      ∀ x y z : E, (X ^ 3 - C 2 : E[X]) = (X - C x) * (X - C y) * (X - C z) →
        x + y = -z ∧ x ∉ ℚ⟮x + y⟯ ∧ y ∉ ℚ⟮x + y⟯ ∧
        (¬ ∃ A : ℚ[X], aeval (x + y) A = x) ∧ ¬ ∃ A : ℚ[X], aeval (x + y) A = y) := by
  obtain ⟨e, -, m, -⟩ := minimal hf
  obtain ⟨hab, hac, hbc⟩ := roots_ne hf
  have ex : ∃ A : Fin 3 → ℚ[X], ∀ i, aeval (a - b) (A i) = ![a, b, c] i := by
    have h (i : Fin 3) := exists_poly (integral hf) (mem_field hf i)
    exact ⟨fun i => (h i).choose, fun i => (h i).choose_spec⟩
  have ex' : ∃ A : Fin 3 → ℚ[X], ∀ i, aeval (a + b) (A i) = ![a, b, c] i := by
    have h (i : Fin 3) := exists_poly (integral_sum hf) (mem_field_sum hf i)
    exact ⟨fun i => (h i).choose, fun i => (h i).choose_spec⟩
  refine ⟨part_a hf, ⟨?_, ?_, ?_, ?_, ex, fun A hA => (rows_difference hf A hA).2.2, ?_⟩,
    ?_, sums hf, ?_, ?_, ex', fun A hA => rows_sum hf A hA, fun x y z hg => ?_⟩
  · rw [m]
    compute_degree!
  · apply le_antisymm
    · rw [adjoin_simple_le_iff]
      exact sub_mem (subset_adjoin ℚ _ (by simp)) (subset_adjoin ℚ _ (by simp))
    · refine adjoin_le_iff.mpr ?_
      rintro x (rfl | rfl | rfl)
      exacts [mem_field hf 0, mem_field hf 1, mem_field hf 2]
  · exact (rows_difference hf _ ex.choose_spec).1
  · exact (rows_difference hf _ ex.choose_spec).2.1
  · exact Set.ncard_eq_three.mpr ⟨_, _, _, fun h => hab (congrFun h 0),
      fun h => hac (congrFun h 0), fun h => hbc (congrFun h 0), rfl⟩
  · linear_combination (vieta hf).1
  · exact Set.ncard_eq_three.mpr ⟨_, _, _, neg_injective.ne hab, neg_injective.ne hac,
      neg_injective.ne hbc, rfl⟩
  · apply le_antisymm
    · rw [adjoin_simple_le_iff]
      exact add_mem (subset_adjoin ℚ _ (by simp)) (subset_adjoin ℚ _ (by simp))
    · refine adjoin_le_iff.mpr ?_
      rintro x (rfl | rfl | rfl)
      exacts [mem_field_sum hf 0, mem_field_sum hf 1, mem_field_sum hf 2]
  · obtain ⟨h1, h2, h3⟩ := cube_two hg
    exact ⟨h1, h2, h3, fun ⟨A, hA⟩ => h2 (by have := aeval_mem (x + y) A; rwa [hA] at this),
      fun ⟨A, hA⟩ => h3 (by have := aeval_mem (x + y) A; rwa [hA] at this)⟩

end Arche.Lessons.Next.N3Equation.Table
