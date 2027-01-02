import Arche.Drills.Claims.ChooseARoot

set_option autoImplicit false

/-!
Certificates for the drills of `library/drills/fld.embeddings.one-root.yaml`.

`ℚ⟮a⟯` is the smallest field that contains `ℚ` and `a`, and `AdjoinSimple.gen ℚ a` is `a` as an element of
it. `E →+* Ω` is the type of the homomorphisms of rings, which send `1` to `1`. `Nat.card` counts; it is `0`
also for an infinite type, so where it says `0` the type is said to be empty.
-/

namespace Arche.Drills.Items.ChooseARoot

open Module IntermediateField Polynomial
open Arche.Lessons.First.W7Extensions
open Arche.Drills.Claims Arche.Drills.Claims.ShortestEquation Arche.Drills.Claims.ChooseARoot

noncomputable section

/-! ### How many pictures? -/

/-- Drill `fld.embeddings.one-root/how-many`. There are `2` homomorphisms from `ℚ(√5)` to `ℝ`; for the real
`t` with `t⁵ = 2` there are `1` from `ℚ(t)` to `ℝ` and `5` to `ℂ`; from `ℚ(i)` to `ℝ` there is none. The
minimal polynomials are `X² - 5`, `X⁵ - 2` and `X² + 1`. The equation `x⁵ = 2` has one real solution and five
complex ones, and no real number has the square `-1`. -/
theorem how_many :
    Nat.card (ℚ⟮√(5 : ℝ)⟯ →+* ℝ) = 2 ∧
    (∀ t : ℝ, t ^ 5 = 2 → Nat.card (ℚ⟮t⟯ →+* ℝ) = 1 ∧ Nat.card (ℚ⟮t⟯ →+* ℂ) = 5 ∧
      minpoly ℚ t = X ^ 5 - 2) ∧
    (IsEmpty (ℚ⟮Complex.I⟯ →+* ℝ) ∧ Nat.card (ℚ⟮Complex.I⟯ →+* ℝ) = 0) ∧
    minpoly ℚ √(5 : ℝ) = X ^ 2 - 5 ∧ minpoly ℚ Complex.I = X ^ 2 + 1 ∧
    Nat.card {x : ℝ // x ^ 5 = 2} = 1 ∧ Nat.card {x : ℂ // x ^ 5 = 2} = 5 ∧ ¬∃ x : ℝ, x ^ 2 = -1 := by
  have no : ¬∃ x : ℝ, x ^ 2 = -1 := fun ⟨x, h⟩ => by nlinarith [sq_nonneg x]
  have i : IsEmpty (ℚ⟮Complex.I⟯ →+* ℝ) := ⟨fun τ => no ⟨τ (AdjoinSimple.gen ℚ Complex.I), by
    rw [← map_pow, show AdjoinSimple.gen ℚ Complex.I ^ 2 = -1 from Subtype.ext Complex.I_sq, map_neg,
      map_one]⟩⟩
  refine ⟨?_, fun t ht => ⟨?_, ?_, ?_⟩, ⟨i, Nat.card_of_isEmpty⟩, ?_, ShortestEquation.table.{0}.2.2.1,
    card_one (odd_root (by decide) (Real.rpow_inv_natCast_pow zero_le_two (n := 5) (by norm_num))),
    by simpa using card_complex Nat.prime_two (n := 5) (by norm_num), no⟩
  · obtain ⟨e, -⟩ := choose_root (Ω := ℝ) Nat.prime_five two_ne_zero (a := √(5 : ℝ)) (by simp)
    rw [Nat.card_congr e]
    exact card_square (by simp) (d := √5) (by positivity)
  · obtain ⟨e, -⟩ := choose_root (Ω := ℝ) Nat.prime_two (n := 5) (by norm_num) (a := t) (by simpa using ht)
    rw [Nat.card_congr e]
    exact card_one (odd_root (by decide) (by simpa using ht))
  · obtain ⟨e, -⟩ := choose_root (Ω := ℂ) Nat.prime_two (n := 5) (by norm_num) (a := t) (by simpa using ht)
    rw [Nat.card_congr e, card_complex Nat.prime_two (by norm_num)]
  · exact C_nat ℚ 2 ▸ root_minpoly Nat.prime_two (n := 5) (by norm_num) (x := t) (by simpa using ht)
  · exact C_nat ℚ 5 ▸ root_minpoly Nat.prime_five two_ne_zero (x := √(5 : ℝ)) (by simp)

/-- Drill `fld.embeddings.one-root/where-can-it-go`. Let `s` and `t` be the real numbers with `s³ = 2` and
`t³ = 4`. A homomorphism from `ℚ(s)` to `ℂ` can send `s` to `z` exactly when `z³ = 2`. So it can send `s` to
`s` and to `ωs`, and not to `-s`, `t` or `2s`, whose cubes are `-2`, `4` and `16`. -/
theorem where_can_it_go (s t : ℝ) (hs : s ^ 3 = 2) (ht : t ^ 3 = 4) :
    let goes (z : ℂ) : Prop := ∃ τ : ℚ⟮s⟯ →+* ℂ, τ (AdjoinSimple.gen ℚ s) = z
    (goes s ∧ ¬goes (-s) ∧ goes (ω * s) ∧ ¬goes t ∧ ¬goes (2 * s)) ∧
    (∀ z, goes z ↔ z ^ 3 = 2) ∧
    (-s : ℂ) ^ 3 = -2 ∧ (t : ℂ) ^ 3 = 4 ∧ (2 * s : ℂ) ^ 3 = 16 := by
  intro goes
  have hs' : (s : ℂ) ^ 3 = 2 := by exact_mod_cast hs
  have c1 : (-s : ℂ) ^ 3 = -2 := by linear_combination -hs'
  have c2 : (t : ℂ) ^ 3 = 4 := by exact_mod_cast ht
  have c3 : (2 * s : ℂ) ^ 3 = 16 := by linear_combination 8 * hs'
  have key (z : ℂ) : goes z ↔ z ^ 3 = 2 := by
    obtain ⟨e, he⟩ := choose_root (Ω := ℂ) Nat.prime_two three_ne_zero (a := s) (by simpa using hs)
    constructor
    · rintro ⟨τ, rfl⟩
      rw [← he]
      simpa using (e τ).2
    · intro h
      exact ⟨e.symm ⟨z, by simpa using h⟩, by rw [← he, Equiv.apply_symm_apply]⟩
  refine ⟨⟨(key _).2 hs', ?_, (key _).2 ?_, ?_, ?_⟩, key, c1, c2, c3⟩
  · rw [key, c1]; norm_num
  · rw [← hs', cube_iff]; exact Or.inr (Or.inl rfl)
  · rw [key, c2]; norm_num
  · rw [key, c3]; norm_num

/-- For each `u` with `u² = 2` and each `v` with `v² = 3` in a field `Ω` there is exactly one homomorphism
`ℚ(√2, √3) → Ω` with `√2 ↦ u` and `√3 ↦ v`. -/
theorem signs {Ω : Type} [Field Ω] [Algebra ℚ Ω] (A B : ℚ⟮√2, √(3 : ℝ)⟯) (hA : (A : ℝ) = √2)
    (hB : (B : ℝ) = √3) (u v : Ω) (hu : u ^ 2 = 2) (hv : v ^ 2 = 3) :
    ∃! τ : ℚ⟮√2, √(3 : ℝ)⟯ →+* Ω, τ A = u ∧ τ B = v := by
  have ex : ∃ τ : ℚ⟮√2, √(3 : ℝ)⟯ →+* Ω, ∀ x : ℚ⟮√2, √(3 : ℝ)⟯, (x : ℝ) = √2 + √3 → τ x = u + v := by
    rw [← sum_field]
    have i : IsIntegral ℚ (√2 + √(3 : ℝ)) := by
      by_contra n
      have h := minpoly.eq_zero n
      rw [sum_minpoly] at h
      exact (show (X ^ 4 - 10 * X ^ 2 + 1 : ℚ[X]).Monic by monicity!).ne_zero h
    obtain ⟨e, he⟩ := choose_rat (Ω := Ω) i sum_minpoly
    refine ⟨e.symm ⟨u + v, ?_⟩, fun x hx => ?_⟩
    · simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_one, map_ofNat]
      linear_combination (u ^ 2 + 4 * u * v + 6 * v ^ 2 - 8) * hu + (v ^ 2 + 4 * u * v + 5) * hv
    · rw [show x = AdjoinSimple.gen ℚ (√2 + √(3 : ℝ)) from Subtype.ext hx, ← he,
        Equiv.apply_symm_apply]
  obtain ⟨τ, h⟩ := ex
  have : CharZero Ω := algebraRat.charZero Ω
  have sum : τ A + τ B = u + v := by
    rw [← map_add]
    exact h _ (congrArg₂ (· + ·) hA hB)
  have prod : (A + B) * (B - A) = 1 := Subtype.ext (by
    change ((A : ℝ) + B) * (B - A) = 1
    rw [hA, hB]
    linear_combination FourNumbers.sq3 - FourNumbers.sq2)
  have prod' : (u + v) * (τ B - τ A) = 1 := by
    rw [← sum, ← map_add, ← map_sub, ← map_mul, prod, map_one]
  have prod'' : (u + v) * (v - u) = 1 := by linear_combination hv - hu
  have diff : τ B - τ A = v - u :=
    mul_left_cancel₀ (left_ne_zero_of_mul_eq_one prod'') (prod'.trans prod''.symm)
  have two : (2 : Ω) ≠ 0 := two_ne_zero
  have a : τ A = u := mul_left_cancel₀ two (by linear_combination sum - diff)
  refine ⟨τ, ⟨a, by linear_combination sum - a⟩, fun σ ⟨sA, sB⟩ => ?_⟩
  refine (overRat _ _).injective (adjoin_algHom_ext ℚ ?_)
  rintro x (rfl | rfl)
  · change σ _ = τ _
    rw [show (⟨√2, _⟩ : ℚ⟮√2, √(3 : ℝ)⟯) = A from Subtype.ext hA.symm, sA, a]
  · change σ _ = τ _
    rw [show (⟨√3, _⟩ : ℚ⟮√2, √(3 : ℝ)⟯) = B from Subtype.ext hB.symm, sB]
    linear_combination a - sum

/-- Drill `fld.embeddings.one-root/to-itself`. The numbers of homomorphisms from the field to itself are `2`
for `ℚ(√2)`, `1` for `ℚ(s)` with the real cube root `s` of `2`, and `4` for `ℚ(√2, √3)`. In the first, `√2`
can go to `√2` or `-√2`; in the second there is only one element with the cube `2`; in the third, for `u = √2`
or `-√2` and `v = √3` or `-√3` there is exactly one homomorphism with `√2 ↦ u` and `√3 ↦ v`, and each one is
of this kind. `X² - 3` has no root in `ℚ(√2)`. -/
theorem to_itself :
    (Nat.card (ℚ⟮√(2 : ℝ)⟯ →+* ℚ⟮√(2 : ℝ)⟯) = 2 ∧
      ∀ b : ℚ⟮√(2 : ℝ)⟯, (∃ τ : ℚ⟮√(2 : ℝ)⟯ →+* ℚ⟮√(2 : ℝ)⟯, τ (AdjoinSimple.gen ℚ √2) = b) ↔
        b = AdjoinSimple.gen ℚ √2 ∨ b = -AdjoinSimple.gen ℚ √2) ∧
    (∀ s : ℝ, s ^ 3 = 2 → Nat.card (ℚ⟮s⟯ →+* ℚ⟮s⟯) = 1 ∧ Nat.card {b : ℚ⟮s⟯ // b ^ 3 = 2} = 1) ∧
    Nat.card (ℚ⟮√2, √(3 : ℝ)⟯ →+* ℚ⟮√2, √(3 : ℝ)⟯) = 4 ∧
    (∀ A B : ℚ⟮√2, √(3 : ℝ)⟯, (A : ℝ) = √2 → (B : ℝ) = √3 →
      (∀ u v, u = A ∨ u = -A → v = B ∨ v = -B →
        ∃! τ : ℚ⟮√2, √(3 : ℝ)⟯ →+* ℚ⟮√2, √(3 : ℝ)⟯, τ A = u ∧ τ B = v) ∧
      ∀ τ : ℚ⟮√2, √(3 : ℝ)⟯ →+* ℚ⟮√2, √(3 : ℝ)⟯, (τ A = A ∨ τ A = -A) ∧ (τ B = B ∨ τ B = -B)) ∧
    ¬∃ b : ℚ⟮√(2 : ℝ)⟯, b ^ 2 = 3 := by
  have h2 := FourNumbers.sq2
  have h3 := FourNumbers.sq3
  have third (A B : ℚ⟮√2, √(3 : ℝ)⟯) (hA : (A : ℝ) = √2) (hB : (B : ℝ) = √3) :
      A ^ 2 = 2 ∧ B ^ 2 = 3 ∧ A ≠ 0 ∧ B ≠ 0 := by
    refine ⟨Subtype.ext ?_, Subtype.ext ?_, ?_, ?_⟩
    · change (A : ℝ) ^ 2 = 2
      rw [hA, h2]
    · change (B : ℝ) ^ 2 = 3
      rw [hB, h3]
    · rintro rfl
      exact (by positivity : √(2 : ℝ) ≠ 0) hA.symm
    · rintro rfl
      exact (by positivity : √(3 : ℝ) ≠ 0) hB.symm
  have sq (F : Type) [Field F] [Algebra ℚ F] (τ : ℚ⟮√2, √(3 : ℝ)⟯ →+* F) (x : ℚ⟮√2, √(3 : ℝ)⟯) (n : ℕ)
      [n.AtLeastTwo] (h : x ^ 2 = OfNat.ofNat n) : τ x ^ 2 = OfNat.ofNat n := by
    rw [← map_pow, h, map_ofNat]
  refine ⟨?_, fun s hs => ?_, ?_, fun A B hA hB => ?_, ?_⟩
  · obtain ⟨e, he⟩ := choose_root (Ω := ℚ⟮√(2 : ℝ)⟯) Nat.prime_two two_ne_zero (a := √(2 : ℝ)) (by simp)
    have g : AdjoinSimple.gen ℚ √(2 : ℝ) ^ 2 = ((2 : ℕ) : ℚ⟮√(2 : ℝ)⟯) := Subtype.ext (by
      change √(2 : ℝ) ^ 2 = ((2 : ℕ) : ℝ)
      rw [h2, Nat.cast_ofNat])
    have g0 : AdjoinSimple.gen ℚ √(2 : ℝ) ≠ 0 := fun h =>
      (by positivity : √(2 : ℝ) ≠ 0) (congrArg Subtype.val h)
    refine ⟨by rw [Nat.card_congr e]; exact card_square g g0, fun b => ?_⟩
    rw [← square_iff g]
    constructor
    · rintro ⟨τ, rfl⟩
      rw [← he]
      exact (e τ).2
    · exact fun h => ⟨e.symm ⟨b, h⟩, by rw [← he, Equiv.apply_symm_apply]⟩
  · obtain ⟨e, -⟩ := choose_root (Ω := ℚ⟮s⟯) Nat.prime_two three_ne_zero (a := s) (by simpa using hs)
    have one : Nat.card (ℚ⟮s⟯ →+* ℚ⟮s⟯) = 1 :=
      Nat.card_eq_one_iff_exists.2 ⟨_, (itself s hs).2⟩
    refine ⟨one, ?_⟩
    rw [Nat.card_congr e] at one
    simpa using one
  · let A : ℚ⟮√2, √(3 : ℝ)⟯ := ⟨√2, subset_adjoin ℚ _ (by simp)⟩
    let B : ℚ⟮√2, √(3 : ℝ)⟯ := ⟨√3, subset_adjoin ℚ _ (by simp)⟩
    obtain ⟨a, b, a0, b0⟩ := third A B rfl rfl
    let f : (ℚ⟮√2, √(3 : ℝ)⟯ →+* ℚ⟮√2, √(3 : ℝ)⟯) →
        {u : ℚ⟮√2, √(3 : ℝ)⟯ // u ^ 2 = 2} × {v : ℚ⟮√2, √(3 : ℝ)⟯ // v ^ 2 = 3} :=
      fun τ => (⟨τ A, sq _ τ A 2 a⟩, ⟨τ B, sq _ τ B 3 b⟩)
    have bij : Function.Bijective f := by
      constructor
      · intro τ σ h
        have h1 : τ A = σ A := congrArg (fun z => (z.1 : ℚ⟮√2, √(3 : ℝ)⟯)) h
        have h2 : τ B = σ B := congrArg (fun z => (z.2 : ℚ⟮√2, √(3 : ℝ)⟯)) h
        exact (signs A B rfl rfl (σ A) (σ B) (sq _ σ A 2 a) (sq _ σ B 3 b)).unique ⟨h1, h2⟩ ⟨rfl, rfl⟩
      · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
        obtain ⟨τ, ⟨h1, h2⟩, -⟩ := signs A B rfl rfl u v hu hv
        exact ⟨τ, Prod.ext (Subtype.ext h1) (Subtype.ext h2)⟩
    rw [Nat.card_congr (Equiv.ofBijective f bij), Nat.card_prod, card_square a a0, card_square b b0]
  · obtain ⟨a, b, -, -⟩ := third A B hA hB
    exact ⟨fun u v hu hv => signs A B hA hB u v ((square_iff a u).2 hu) ((square_iff b v).2 hv),
      fun τ => ⟨(square_iff a _).1 (sq _ τ A 2 a), (square_iff b _).1 (sq _ τ B 3 b)⟩⟩
  · rintro ⟨b, hb⟩
    refine FourNumbers.not_mem ?_
    rcases (square_iff h3 (b : ℝ)).1 (congrArg Subtype.val hb) with h | h
    · exact h ▸ b.2
    · exact neg_mem_iff.1 (h ▸ b.2)

/-! ### Exchange the root -/

/-- Drill `fld.embeddings.one-root/other-power`. If `(1 + √2)³ = p + q√2` and `(1 - √2)³ = r + s√2` with
integers, then `p = 7`, `q = 5`, `r = 7` and `s = -5`; and these integers do it. Also
`(1 + √2)² = 3 + 2√2`. -/
theorem other_power :
    (∀ p q r s : ℤ, (1 + √(2 : ℝ)) ^ 3 = p + q * √2 → (1 - √(2 : ℝ)) ^ 3 = r + s * √2 →
      p = 7 ∧ q = 5 ∧ r = 7 ∧ s = -5) ∧
    (1 + √(2 : ℝ)) ^ 3 = 7 + 5 * √2 ∧ (1 - √(2 : ℝ)) ^ 3 = 7 + (-5) * √2 ∧
    (1 + √(2 : ℝ)) ^ 2 = 3 + 2 * √2 := by
  have h2 := FourNumbers.sq2
  have e : (1 + √(2 : ℝ)) ^ 3 = 7 + 5 * √2 := by linear_combination (√2 + 3) * h2
  have e' : (1 - √(2 : ℝ)) ^ 3 = 7 + (-5) * √2 := by linear_combination (3 - √2) * h2
  have inj (a b c d : ℤ) (h : (a : ℝ) + b * √2 = c + d * √2) : a = c ∧ b = d := by
    have := (calculator.1 √2 h2).2.2.2 (a₁ := ((a : ℚ), (b : ℚ))) (a₂ := ((c : ℚ), (d : ℚ)))
      (by simpa [display] using h)
    obtain ⟨h1, h2⟩ := Prod.mk.inj this
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  refine ⟨fun p q r s h h' => ?_, e, e', by linear_combination h2⟩
  obtain ⟨h1, h2⟩ := inj p q 7 5 (by rw [← h, e]; norm_num)
  obtain ⟨h3, h4⟩ := inj r s 7 (-5) (by rw [← h', e']; norm_num)
  exact ⟨h1, h2, h3, h4⟩

/-- There is a homomorphism `ℚ(√2) → ℝ` with `√2 ↦ -√2`. -/
theorem exchange : ∃ τ : ℚ⟮√(2 : ℝ)⟯ →+* ℝ, τ (AdjoinSimple.gen ℚ √2) = -√2 := by
  obtain ⟨e, he⟩ := choose_root (Ω := ℝ) Nat.prime_two two_ne_zero (a := √(2 : ℝ)) (by simp)
  exact ⟨e.symm ⟨-√2, by simp⟩, by rw [← he, Equiv.apply_symm_apply]⟩

/-- Drill `fld.embeddings.one-root/positive`. A homomorphism `ℚ(√2) → ℝ` need not send positive numbers to
positive ones: there is one with `√2 ↦ -√2`, and `√2 > 0 > -√2`. Every positive real number is the square of a
real number, a homomorphism sends squares to squares, and `√2` is not a square in `ℚ(√2)`. -/
theorem positive :
    (¬∀ (τ : ℚ⟮√(2 : ℝ)⟯ →+* ℝ) (x : ℚ⟮√(2 : ℝ)⟯), 0 < (x : ℝ) → 0 < τ x) ∧
    (∃ τ : ℚ⟮√(2 : ℝ)⟯ →+* ℝ, τ (AdjoinSimple.gen ℚ √2) = -√2) ∧ 0 < √(2 : ℝ) ∧ -√(2 : ℝ) < 0 ∧
    (∀ x : ℝ, 0 < x → ∃ y, x = y ^ 2) ∧
    (∀ (τ : ℚ⟮√(2 : ℝ)⟯ →+* ℝ) (y : ℚ⟮√(2 : ℝ)⟯), τ (y ^ 2) = τ y ^ 2) ∧
    ¬∃ y : ℚ⟮√(2 : ℝ)⟯, AdjoinSimple.gen ℚ √2 = y ^ 2 := by
  have pos : 0 < √(2 : ℝ) := by positivity
  obtain ⟨τ, h⟩ := exchange
  refine ⟨fun all => ?_, ⟨τ, h⟩, pos, by linarith, fun x hx => ⟨√x, (Real.sq_sqrt hx.le).symm⟩,
    fun τ y => map_pow τ y 2, ?_⟩
  · have := all τ (AdjoinSimple.gen ℚ √2) pos
    rw [h] at this
    linarith
  · rintro ⟨y, hy⟩
    rw [hy, map_pow] at h
    nlinarith [sq_nonneg (τ y)]

/-- Drill `fld.embeddings.one-root/greater-than-one`. The first two lines are true: there is a homomorphism
`ℚ(√2) → ℝ` with `√2 ↦ -√2`, and an equation `f(√2) = g(√2)` with polynomials `f`, `g` over `ℚ` remains true
for `-√2`. The third line does not follow: `√2 > 1` is true and `-√2 > 1` is false. -/
theorem greater_than_one :
    (∃ τ : ℚ⟮√(2 : ℝ)⟯ →+* ℝ, τ (AdjoinSimple.gen ℚ √2) = -√2) ∧
    (∀ f g : ℚ[X], aeval √(2 : ℝ) f = aeval √(2 : ℝ) g → aeval (-√(2 : ℝ)) f = aeval (-√(2 : ℝ)) g) ∧
    √(2 : ℝ) > 1 ∧ ¬-√(2 : ℝ) > 1 := by
  have h2 := FourNumbers.sq2
  have pos : 0 < √(2 : ℝ) := by positivity
  refine ⟨exchange, ?_, by nlinarith, by linarith⟩
  refine (one_root.{0, 0, 0}.1 ℚ ℝ ℝ √2 DegreesMultiply.degree_two.1).2.2.2.2.2 _ ?_
  rw [ShortestEquation.table.{0}.1]
  simp only [map_sub, map_pow, aeval_X, map_ofNat]
  rw [neg_sq, h2, sub_self]

/-! ### Which roots, and over which field? -/

/-- For a real `a` with `a⁴ = 2`, the homomorphisms `ℚ(a) → Ω` that send the element `x = a²`
to `c`, where `c² = 2`, correspond to the `b` in `Ω` with `b² = c`. -/
theorem over_square {Ω : Type} [Field Ω] [Algebra ℚ Ω] {a : ℝ} (ha : a ^ 4 = 2) (x : ℚ⟮a⟯)
    (hx : (x : ℝ) = a ^ 2) (c : Ω) (hc : c ^ 2 = 2) :
    Nat.card {τ : ℚ⟮a⟯ →+* Ω // τ x = c} = Nat.card {b : Ω // b ^ 2 = c} := by
  obtain ⟨e, he⟩ := choose_root (Ω := Ω) Nat.prime_two (n := 4) (by norm_num) (a := a) (by simpa using ha)
  have x' : x = AdjoinSimple.gen ℚ a ^ 2 := Subtype.ext hx
  refine Nat.card_congr (Equiv.ofBijective (fun τ => ⟨τ.1 (AdjoinSimple.gen ℚ a), ?_⟩) ⟨?_, ?_⟩)
  · rw [← map_pow, ← x', τ.2]
  · intro τ σ h
    refine Subtype.ext (e.injective (Subtype.ext ?_))
    rw [he, he]
    exact congrArg Subtype.val h
  · rintro ⟨b, hb⟩
    have hb' : b ^ 4 = ((2 : ℕ) : Ω) := by
      rw [show 4 = 2 * 2 by norm_num, pow_mul, hb, hc, Nat.cast_ofNat]
    have g : e.symm ⟨b, hb'⟩ (AdjoinSimple.gen ℚ a) = b := by rw [← he, Equiv.apply_symm_apply]
    exact ⟨⟨e.symm ⟨b, hb'⟩, by rw [x', map_pow, g, hb]⟩, Subtype.ext g⟩

/-- Drill `fld.embeddings.one-root/fourth-root`. Let `a > 0` and `a⁴ = 2`. Then `a² = √2`, so `√2` is an
element `x` of `ℚ(a)`. There are `2` homomorphisms `ℚ(a) → ℝ` with `√2 ↦ √2`, none with `√2 ↦ -√2`, and `2`
homomorphisms `ℚ(a) → ℂ` with `√2 ↦ -√2`. Two real numbers have the square `√2`, no real number has the square
`-√2`, and two complex numbers have it. -/
theorem fourth_root (a : ℝ) (a0 : 0 < a) (ha : a ^ 4 = 2) :
    a ^ 2 = √2 ∧ √2 ∈ ℚ⟮a⟯ ∧
    (∀ x : ℚ⟮a⟯, (x : ℝ) = √2 →
      Nat.card {τ : ℚ⟮a⟯ →+* ℝ // τ x = √2} = 2 ∧
      (IsEmpty {τ : ℚ⟮a⟯ →+* ℝ // τ x = -√2} ∧ Nat.card {τ : ℚ⟮a⟯ →+* ℝ // τ x = -√2} = 0) ∧
      Nat.card {τ : ℚ⟮a⟯ →+* ℂ // τ x = -((√2 : ℝ) : ℂ)} = 2) ∧
    Nat.card {b : ℝ // b ^ 2 = √2} = 2 ∧ (¬∃ b : ℝ, b ^ 2 = -√2) ∧
    Nat.card {b : ℂ // b ^ 2 = -((√2 : ℝ) : ℂ)} = 2 := by
  have h2 := FourNumbers.sq2
  have pos : 0 < √(2 : ℝ) := by positivity
  have sq : a ^ 2 = √2 := ((Real.sqrt_eq_iff_eq_sq (by norm_num) (sq_nonneg a)).2 (by
    rw [← ha]; ring)).symm
  have r2 : Nat.card {b : ℝ // b ^ 2 = √2} = 2 := card_square sq a0.ne'
  have r0 : ¬∃ b : ℝ, b ^ 2 = -√2 := fun ⟨b, hb⟩ => by nlinarith [sq_nonneg b]
  have c2 : Nat.card {b : ℂ // b ^ 2 = -((√2 : ℝ) : ℂ)} = 2 := by
    refine card_square (d := Complex.I * a) ?_
      (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 a0.ne'))
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, sq]
    ring
  refine ⟨sq, sq ▸ pow_mem (mem_adjoin_simple_self ℚ a) 2, fun x hx => ?_, r2, r0, c2⟩
  have hx' : (x : ℝ) = a ^ 2 := hx.trans sq.symm
  have em : IsEmpty {τ : ℚ⟮a⟯ →+* ℝ // τ x = -√2} := ⟨fun ⟨τ, h⟩ => r0 ⟨τ (AdjoinSimple.gen ℚ a), by
    rw [← h, ← map_pow]; exact congrArg τ (Subtype.ext hx'.symm)⟩⟩
  refine ⟨(over_square ha x hx' _ h2).trans r2, ⟨em, Nat.card_of_isEmpty⟩,
    (over_square ha x hx' _ ?_).trans c2⟩
  rw [neg_sq, ← Complex.ofReal_pow, h2, Complex.ofReal_ofNat]

/-- Drill `fld.embeddings.one-root/too-long`. Let `z ≠ 1` be a complex number with `z³ = 1`. The first two
lines are true: `X³ - 1` has three roots in `ℂ`, one of them is `z`, and each homomorphism `ℚ(z) → ℂ` sends `z`
to one of them. The third line does not follow: `1` is one of the three, and no homomorphism sends `z` to `1`,
since each homomorphism is injective and sends `1` to `1`. The minimal polynomial of `z` is `X² + X + 1`. It
has two roots in `ℂ`, and there are two homomorphisms, not three. -/
theorem too_long (z : ℂ) (z1 : z ≠ 1) (hz : z ^ 3 = 1) :
    Nat.card {b : ℂ // b ^ 3 = 1} = 3 ∧
    (∀ τ : ℚ⟮z⟯ →+* ℂ, τ (AdjoinSimple.gen ℚ z) ^ 3 = 1) ∧
    ((1 : ℂ) ^ 3 = 1 ∧ (¬∃ τ : ℚ⟮z⟯ →+* ℂ, τ (AdjoinSimple.gen ℚ z) = 1) ∧
      ∀ τ : ℚ⟮z⟯ →+* ℂ, τ 1 = 1 ∧ Function.Injective τ) ∧
    minpoly ℚ z = X ^ 2 + X + 1 ∧ Nat.card {b : ℂ // b ^ 2 + b + 1 = 0} = 2 ∧
    Nat.card (ℚ⟮z⟯ →+* ℂ) = 2 := by
  have e : z ^ 2 + z + 1 = 0 := (mul_eq_zero.1 (show (z - 1) * (z ^ 2 + z + 1) = 0 by
    linear_combination hz)).resolve_left (sub_ne_zero.2 z1)
  have z0 : z ≠ 0 := by rintro rfl; norm_num at hz
  have zz : z ≠ z ^ 2 := fun h => z1 (mul_left_cancel₀ z0 (by linear_combination -h))
  have z2 : (1 : ℂ) ≠ z ^ 2 := fun h => z1 (by linear_combination hz + z * h)
  have m : minpoly ℚ z = X ^ 2 + X + 1 := by_irreducible (by monicity!)
    (no_root_irreducible _ (Or.inl (by compute_degree!)) fun x hx => by
      simp only [eval_add, eval_pow, eval_X, eval_one] at hx
      nlinarith [sq_nonneg (2 * x + 1)]) (by simpa using e)
  have two : Nat.card {b : ℂ // b ^ 2 + b + 1 = 0} = 2 := by
    refine card_pair zz fun b => ?_
    rw [← sub_eq_zero (a := b) (b := z), ← sub_eq_zero (a := b) (b := z ^ 2), ← mul_eq_zero,
      show (b - z) * (b - z ^ 2) = b ^ 2 + b + 1 by linear_combination hz - b * e]
  refine ⟨?_, fun τ => ?_, ⟨one_pow 3, ?_, fun τ => ⟨map_one τ, τ.injective⟩⟩, m, two, ?_⟩
  · change Nat.card ({b | b ^ 3 = 1} : Set ℂ) = 3
    rw [Nat.card_coe_set_eq, Set.ncard_eq_three]
    refine ⟨1, z, z ^ 2, z1.symm, z2, zz, Set.ext fun b => ?_⟩
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [← sub_eq_zero, ← sub_eq_zero (a := b) (b := 1), ← sub_eq_zero (a := b) (b := z),
      ← sub_eq_zero (a := b) (b := z ^ 2), ← mul_eq_zero, ← mul_eq_zero,
      show (b - 1) * ((b - z) * (b - z ^ 2)) = b ^ 3 - 1 by
        linear_combination (b - 1) * hz - (b - 1) * b * e]
  · rw [← map_pow, show AdjoinSimple.gen ℚ z ^ 3 = 1 from Subtype.ext hz, map_one]
  · rintro ⟨τ, h⟩
    exact z1 (congrArg Subtype.val (τ.injective (h.trans (map_one τ).symm)))
  · obtain ⟨f, -⟩ := choose_rat (Ω := ℂ) (a := z) ⟨X ^ 2 + X + 1, by monicity!, by simpa using e⟩ m
    rw [Nat.card_congr f]
    exact (Nat.card_congr (Equiv.subtypeEquivRight fun b => by simp)).trans two

end

end Arche.Drills.Items.ChooseARoot
