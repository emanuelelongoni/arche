import Mathlib

/-! Certificate of `x.grp.free.tietze.11.solution`. Written in River Pilot, set up with DeepSeek V4.1 Flash (the run does not record its model); read against the text by two Opus 5.6 sessions. -/

namespace Arche.Lessons.EasyPieces.TrivialBraidQuotient

/-!
# Exercise 35

The presented group `P = <a, b | aba = bab, a^4 = b^5>` is trivial.
The missing step is that conjugation by `Δ = aba = bab` exchanges `a` and `b`.
The same argument shows `<a, b | aba = bab, a^n = b^(n+1)>` is trivial for
every `n ≥ 1`.
-/

namespace Exercise35

/-- The relators of `⟨a, b | aba = bab, a^n = b^(n+1)⟩` in the free group on
two generators. -/
def rels (n : ℕ) : Set (FreeGroup (Fin 2)) :=
  { FreeGroup.of (0 : Fin 2) * FreeGroup.of (1 : Fin 2) * FreeGroup.of (0 : Fin 2) *
      (FreeGroup.of (1 : Fin 2) * FreeGroup.of (0 : Fin 2) * FreeGroup.of (1 : Fin 2))⁻¹,
    FreeGroup.of (0 : Fin 2) ^ n * (FreeGroup.of (1 : Fin 2) ^ (n + 1))⁻¹ }

/-- The presented group `⟨a, b | aba = bab, a^n = b^(n+1)⟩`. -/
abbrev P (n : ℕ) : Type := PresentedGroup (rels n)

/-- The generator `a` of `P n`. -/
def a (n : ℕ) : P n := PresentedGroup.of (rels := rels n) (0 : Fin 2)

/-- The generator `b` of `P n`. -/
def b (n : ℕ) : P n := PresentedGroup.of (rels := rels n) (1 : Fin 2)

/-- The element `Δ = aba`. -/
def Delta (n : ℕ) : P n := a n * b n * a n

/-- The first relation `aba = bab` holds in `P n`. -/
lemma rel_aba (n : ℕ) : a n * b n * a n = b n * a n * b n := by
  have h := PresentedGroup.one_of_mem (rels := rels n)
    (x := FreeGroup.of (0 : Fin 2) * FreeGroup.of (1 : Fin 2) * FreeGroup.of (0 : Fin 2) *
      (FreeGroup.of (1 : Fin 2) * FreeGroup.of (0 : Fin 2) * FreeGroup.of (1 : Fin 2))⁻¹)
    (by simp [rels])
  have h' : (a n * b n * a n) * (b n * a n * b n)⁻¹ = 1 := by
    simpa [a, b, PresentedGroup.of, map_mul, map_inv] using h
  exact eq_of_mul_inv_eq_one h'

/-- The second relation `a^n = b^(n+1)` holds in `P n`. -/
lemma rel_pow (n : ℕ) : a n ^ n = b n ^ (n + 1) := by
  have h := PresentedGroup.one_of_mem (rels := rels n)
    (x := FreeGroup.of (0 : Fin 2) ^ n * (FreeGroup.of (1 : Fin 2) ^ (n + 1))⁻¹)
    (by simp [rels])
  have h' : (a n ^ n) * (b n ^ (n + 1))⁻¹ = 1 := by
    simpa [a, b, PresentedGroup.of, map_mul, map_inv, map_pow] using h
  exact eq_of_mul_inv_eq_one h'

/-- In any group, the relations `aba = bab` and `a^n = b^(n+1)` force
`a = b = 1`. -/
lemma group_trivial_of_relations {G : Type*} [Group G] (n : ℕ) (a b : G)
    (hab : a * b * a = b * a * b) (hpow : a ^ n = b ^ (n + 1)) :
    a = 1 ∧ b = 1 := by
  let Δ : G := a * b * a
  have hΔa : Δ * a = b * Δ := by
    change (a * b * a) * a = b * (a * b * a)
    calc
      (a * b * a) * a = (b * a * b) * a := by rw [hab]
      _ = b * (a * b * a) := by simp [mul_assoc]
  have hΔb : Δ * b = a * Δ := by
    change (a * b * a) * b = a * (a * b * a)
    calc
      (a * b * a) * b = a * (b * a * b) := by simp [mul_assoc]
      _ = a * (a * b * a) := by rw [← hab]
  have hconj_a : Δ * a * Δ⁻¹ = b := by
    have h := congrArg (fun x => x * Δ⁻¹) hΔa
    simpa [mul_assoc] using h
  have hconj_b : Δ * b * Δ⁻¹ = a := by
    have h := congrArg (fun x => x * Δ⁻¹) hΔb
    simpa [mul_assoc] using h
  have hstep3 : b ^ n = a ^ (n + 1) := by
    have h := congrArg (fun x => Δ * x * Δ⁻¹) hpow
    have hL : Δ * a ^ n * Δ⁻¹ = b ^ n := by
      rw [← conj_pow, hconj_a]
    have hR : Δ * b ^ (n + 1) * Δ⁻¹ = a ^ (n + 1) := by
      rw [← conj_pow, hconj_b]
    exact hL.symm.trans (h.trans hR)
  have hstep4 : a * b = 1 := by
    have h : a ^ n = a ^ n * (a * b) := by
      calc
        a ^ n = b ^ (n + 1) := hpow
        _ = b ^ n * b := by rw [pow_succ]
        _ = a ^ (n + 1) * b := by rw [hstep3]
        _ = (a ^ n * a) * b := by rw [pow_succ]
        _ = a ^ n * (a * b) := by simp [mul_assoc]
    have h2 := congrArg (fun x => (a ^ n)⁻¹ * x) h
    simpa [mul_assoc] using h2.symm
  have hb : b = a⁻¹ := eq_inv_of_mul_eq_one_right hstep4
  have ha_inv : a = a⁻¹ := by
    have h := hab
    rw [hb] at h
    simpa [mul_assoc] using h
  have ha2 : a ^ 2 = 1 := by
    rw [pow_two]
    exact mul_eq_one_iff_eq_inv.mpr ha_inv
  have hb_eq_a : b = a := by
    rw [hb]
    exact ha_inv.symm
  have ha1 : a = 1 := by
    have h : a ^ n = a ^ (n + 1) := by
      calc
        a ^ n = b ^ (n + 1) := hpow
        _ = a ^ (n + 1) := by rw [hb_eq_a]
    have h2 : a ^ n = a ^ n * a := by
      simpa [pow_succ] using h
    have h3 := congrArg (fun x => (a ^ n)⁻¹ * x) h2
    simpa [mul_assoc] using h3.symm
  exact ⟨ha1, by rw [hb_eq_a, ha1]⟩

/-- `Δ = b a b` in `P n`. -/
lemma Delta_eq_bab (n : ℕ) : Delta n = b n * a n * b n := rel_aba n

/-- Step 2, first calculation: `Δ a = b Δ`. -/
lemma Delta_mul_a (n : ℕ) : Delta n * a n = b n * Delta n := by
  calc
    Delta n * a n = (a n * b n * a n) * a n := rfl
    _ = (b n * a n * b n) * a n := by rw [rel_aba n]
    _ = b n * (a n * b n * a n) := by simp [mul_assoc]
    _ = b n * Delta n := rfl

/-- Step 2, second calculation: `Δ b = a Δ`. -/
lemma Delta_mul_b (n : ℕ) : Delta n * b n = a n * Delta n := by
  calc
    Delta n * b n = (a n * b n * a n) * b n := rfl
    _ = a n * (b n * a n * b n) := by simp [mul_assoc]
    _ = a n * (a n * b n * a n) := by rw [← rel_aba n]
    _ = a n * Delta n := rfl

/-- Step 2: conjugation by `Δ` sends `a` to `b`. -/
lemma conj_a (n : ℕ) : Delta n * a n * (Delta n)⁻¹ = b n := by
  have h := congrArg (fun x => x * (Delta n)⁻¹) (Delta_mul_a n)
  simpa [mul_assoc] using h

/-- Step 2: conjugation by `Δ` sends `b` to `a`. -/
lemma conj_b (n : ℕ) : Delta n * b n * (Delta n)⁻¹ = a n := by
  have h := congrArg (fun x => x * (Delta n)⁻¹) (Delta_mul_b n)
  simpa [mul_assoc] using h

/-- Step 3, in general: conjugating `a^n = b^(n+1)` by `Δ` gives
`b^n = a^(n+1)`. -/
lemma step3 (n : ℕ) : b n ^ n = a n ^ (n + 1) := by
  have h := congrArg (fun x => Delta n * x * (Delta n)⁻¹) (rel_pow n)
  have hL : Delta n * a n ^ n * (Delta n)⁻¹ = b n ^ n := by
    rw [← conj_pow, conj_a n]
  have hR : Delta n * b n ^ (n + 1) * (Delta n)⁻¹ = a n ^ (n + 1) := by
    rw [← conj_pow, conj_b n]
  exact hL.symm.trans (h.trans hR)

/-- Step 4, the power identity `a^n = b^n * b`. -/
lemma step4_pow (n : ℕ) : a n ^ n = b n ^ n * b n := by
  calc
    a n ^ n = b n ^ (n + 1) := rel_pow n
    _ = b n ^ n * b n := by rw [pow_succ]

/-- Step 4: `a^n = a^n * (a b)`, and cancelling `a^n` gives `a b = 1`. -/
lemma step4_ab (n : ℕ) : a n * b n = 1 := by
  have h : a n ^ n = a n ^ n * (a n * b n) := by
    calc
      a n ^ n = b n ^ n * b n := step4_pow n
      _ = a n ^ (n + 1) * b n := by rw [step3 n]
      _ = (a n ^ n * a n) * b n := by rw [pow_succ]
      _ = a n ^ n * (a n * b n) := by simp [mul_assoc]
  have h2 := congrArg (fun x => (a n ^ n)⁻¹ * x) h
  simpa [mul_assoc] using h2.symm

/-- Step 4: `b = a⁻¹`. -/
lemma step4_b_inv (n : ℕ) : b n = (a n)⁻¹ :=
  eq_inv_of_mul_eq_one_right (step4_ab n)

/-- Step 5, substituting `b = a⁻¹` into `a b a = b a b`. -/
lemma step5_subst (n : ℕ) (hb : b n = (a n)⁻¹) :
    a n * b n * a n = a n ∧ b n * a n * b n = (a n)⁻¹ := by
  constructor
  · rw [hb]
    simp
  · rw [hb]
    simp

/-- Step 5: putting `b = a⁻¹` in `a b a = b a b` gives `a = a⁻¹`. -/
lemma step5_a_inv (n : ℕ) : a n = (a n)⁻¹ := by
  have h := rel_aba n
  rw [step4_b_inv n] at h
  simpa [mul_assoc] using h

/-- Step 5: `a² = 1`. -/
lemma step5_a_sq (n : ℕ) : a n ^ 2 = 1 := by
  rw [pow_two]
  exact mul_eq_one_iff_eq_inv.mpr (step5_a_inv n)

/-- Step 5: `b = a`. -/
lemma step5_b_eq_a (n : ℕ) : b n = a n := by
  rw [step4_b_inv n]
  exact (step5_a_inv n).symm

/-- Step 6, general form: `a^n = a^(n+1)`. -/
lemma step6_pow (n : ℕ) : a n ^ n = a n ^ (n + 1) := by
  calc
    a n ^ n = b n ^ (n + 1) := rel_pow n
    _ = a n ^ (n + 1) := by rw [step5_b_eq_a n]

/-- Step 6, general form: `a = 1`. -/
lemma a_eq_one (n : ℕ) : a n = 1 := by
  have h2 : a n ^ n = a n ^ n * a n := by
    simpa [pow_succ] using step6_pow n
  have h3 := congrArg (fun x => (a n ^ n)⁻¹ * x) h2
  simpa [mul_assoc] using h3.symm

/-- Step 6: `b = 1`. -/
lemma b_eq_one (n : ℕ) : b n = 1 := by
  rw [step5_b_eq_a n, a_eq_one n]

/-- Since `P n` is generated by `a` and `b`, it is trivial. -/
lemma P_trivial (n : ℕ) : ∀ x : P n, x = 1 := by
  intro x
  have hmem : x ∈ (⊥ : Subgroup (P n)) := by
    apply PresentedGroup.generated_by (rels n) ⊥
    intro j
    fin_cases j
    · change a n ∈ (⊥ : Subgroup (P n))
      rw [a_eq_one n]
      exact Subgroup.one_mem ⊥
    · change b n ∈ (⊥ : Subgroup (P n))
      rw [b_eq_one n]
      exact Subgroup.one_mem ⊥
  exact Subgroup.mem_bot.mp hmem

/-- `P n` is trivial, in the `Subsingleton` form. -/
lemma P_subsingleton (n : ℕ) : Subsingleton (P n) :=
  ⟨fun x y => by rw [P_trivial n x, P_trivial n y]⟩

/-- The complete statement of Exercise 35 and its solution. -/
theorem main :
    -- The defining relations of `P = <a, b | aba = bab, a^4 = b^5>`.
    (a 4 * b 4 * a 4 = b 4 * a 4 * b 4 ∧
      a 4 ^ 4 = b 4 ^ 5 ∧
      Delta 4 = a 4 * b 4 * a 4 ∧
      Delta 4 = b 4 * a 4 * b 4) ∧
    -- Step 2 (the missing step): conjugation by `Δ` exchanges `a` and `b`.
    (Delta 4 * a 4 = b 4 * Delta 4 ∧
      Delta 4 * b 4 = a 4 * Delta 4 ∧
      Delta 4 * a 4 * (Delta 4)⁻¹ = b 4 ∧
      Delta 4 * b 4 * (Delta 4)⁻¹ = a 4) ∧
    -- Step 3.
    (b 4 ^ 4 = a 4 ^ 5) ∧
    -- Step 4.
    (a 4 ^ 4 = b 4 ^ 4 * b 4 ∧
      a 4 * b 4 = 1 ∧
      b 4 = (a 4)⁻¹) ∧
    -- Step 5.
    (b 4 = (a 4)⁻¹ →
        a 4 * b 4 * a 4 = a 4 ∧ b 4 * a 4 * b 4 = (a 4)⁻¹) ∧
    (a 4 = (a 4)⁻¹ ∧
      a 4 ^ 2 = 1 ∧
      b 4 = a 4) ∧
    -- Step 6.
    (a 4 ^ 4 = 1 ∧
      b 4 ^ 5 = a 4 ∧
      a 4 = 1 ∧
      b 4 = 1 ∧
      (∀ x : P 4, x = 1) ∧
      Subsingleton (P 4)) ∧
    -- Generalisation to every `n ≥ 1`.
    (∀ n : ℕ, 1 ≤ n →
      (a n * b n * a n = b n * a n * b n ∧
        a n ^ n = b n ^ (n + 1) ∧
        Delta n = a n * b n * a n ∧
        Delta n = b n * a n * b n ∧
        Delta n * a n = b n * Delta n ∧
        Delta n * b n = a n * Delta n ∧
        Delta n * a n * (Delta n)⁻¹ = b n ∧
        Delta n * b n * (Delta n)⁻¹ = a n ∧
        b n ^ n = a n ^ (n + 1) ∧
        a n ^ n = b n ^ n * b n ∧
        a n * b n = 1 ∧
        b n = (a n)⁻¹ ∧
        a n = (a n)⁻¹ ∧
        a n ^ 2 = 1 ∧
        b n = a n ∧
        a n ^ n = a n ^ (n + 1) ∧
        a n = 1 ∧
        b n = 1 ∧
        (∀ x : P n, x = 1) ∧
        Subsingleton (P n))) := by
  have hspec_a4 : a 4 ^ 4 = 1 := by
    calc
      a 4 ^ 4 = (a 4 ^ 2) ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul]
      _ = 1 := by rw [step5_a_sq 4, one_pow]
  have hspec_b5 : b 4 ^ 5 = a 4 := by
    rw [step5_b_eq_a 4]
    calc
      a 4 ^ 5 = a 4 ^ 4 * a 4 := by
        rw [show (5 : ℕ) = 4 + 1 by norm_num, pow_succ]
      _ = a 4 := by rw [hspec_a4, one_mul]
  have hspec_a1 : a 4 = 1 := by
    rw [← hspec_b5, ← rel_pow 4]
    exact hspec_a4
  refine ⟨⟨rel_aba 4, rel_pow 4, rfl, Delta_eq_bab 4⟩,
    ⟨Delta_mul_a 4, Delta_mul_b 4, conj_a 4, conj_b 4⟩,
    step3 4,
    ⟨step4_pow 4, step4_ab 4, step4_b_inv 4⟩,
    step5_subst 4,
    ⟨step5_a_inv 4, step5_a_sq 4, step5_b_eq_a 4⟩,
    ⟨hspec_a4, hspec_b5, hspec_a1, b_eq_one 4, P_trivial 4, P_subsingleton 4⟩,
    ?_⟩
  intro n hn
  refine ⟨rel_aba n, rel_pow n, rfl, Delta_eq_bab n,
    Delta_mul_a n, Delta_mul_b n, conj_a n, conj_b n,
    step3 n, step4_pow n, step4_ab n, step4_b_inv n,
    step5_a_inv n, step5_a_sq n, step5_b_eq_a n,
    step6_pow n, a_eq_one n, b_eq_one n, P_trivial n,
    P_subsingleton n⟩

end Exercise35

end Arche.Lessons.EasyPieces.TrivialBraidQuotient
