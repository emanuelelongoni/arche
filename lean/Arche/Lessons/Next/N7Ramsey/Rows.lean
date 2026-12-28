import Arche.Lessons.Ramsey.HalesJewett
import Arche.Lessons.Ramsey.Pigeonhole

/-! Rows of equally spaced numbers: nine numbers, three blocks, and the step in the same colour. -/

namespace Arche.Lessons.Next.N7Ramsey.Rows
open Finset

/-! ## Nine numbers in two colours -/

/-- Three equally spaced numbers of one colour among `1, …, N`. -/
def Row (χ : ℕ → Bool) (N : ℕ) : Prop :=
  ∃ a d : ℕ, 1 ≤ a ∧ 1 ≤ d ∧ a + 2 * d ≤ N ∧ χ a = χ (a + d) ∧ χ (a + d) = χ (a + 2 * d)

/-- The colours red, red, blue, blue, red, red, blue, blue. -/
def eight (x : ℕ) : Bool := decide (x ∈ ({1, 2, 5, 6} : Finset ℕ))

/-- Step 1: the first and the last number have an even difference below 8 and one colour, so they
are one of the four pairs below, and the colour of the mean is the other one. -/
lemma eight_free : ¬ Row eight 8 := by
  rintro ⟨a, d, ha, hd, le, e, f⟩
  have ends : ∀ a ∈ Icc 1 8, ∀ d ∈ Icc 1 3, a + 2 * d ≤ 8 → eight a = eight (a + 2 * d) →
      (a, a + 2 * d) ∈ ({(1, 5), (2, 6), (3, 7), (4, 8)} : Finset (ℕ × ℕ)) := by decide
  have h := ends a (mem_Icc.mpr ⟨ha, by omega⟩) d (mem_Icc.mpr ⟨hd, by omega⟩) le (e.trans f)
  simp only [mem_insert, mem_singleton, Prod.mk.injEq] at h
  have means : eight 1 ≠ eight 3 ∧ eight 2 ≠ eight 4 ∧ eight 3 ≠ eight 5 ∧ eight 4 ≠ eight 6 := by
    decide
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> obtain rfl : d = 2 := by omega
  · exact means.1 e
  · exact means.2.1 e
  · exact means.2.2.1 e
  · exact means.2.2.2 e

/-- A row in the reflected colouring is a row in the colouring. -/
lemma Row.reflect {χ : ℕ → Bool} (h : Row (fun x => χ (10 - x)) 9) : Row χ 9 := by
  obtain ⟨a, d, ha, hd, le, e, f⟩ := h
  refine ⟨10 - (a + 2 * d), d, by omega, hd, by omega, ?_, ?_⟩
  · rw [show 10 - (a + 2 * d) + d = 10 - (a + d) by omega]
    exact f.symm
  · rw [show 10 - (a + 2 * d) + d = 10 - (a + d) by omega,
      show 10 - (a + 2 * d) + 2 * d = 10 - a by omega]
    exact e.symm

/-- If two of three equally spaced numbers have the colour `b`, the third has the other one. -/
lemma other {χ : ℕ → Bool} (no : ¬ Row χ 9) (a d : ℕ) (ha : 1 ≤ a) (hd : 1 ≤ d)
    (le : a + 2 * d ≤ 9) (b : Bool) :
    (χ a = b → χ (a + d) = b → χ (a + 2 * d) = !b) ∧
    (χ a = b → χ (a + 2 * d) = b → χ (a + d) = !b) ∧
    (χ (a + d) = b → χ (a + 2 * d) = b → χ a = !b) := by
  have h : ¬ (χ a = χ (a + d) ∧ χ (a + d) = χ (a + 2 * d)) :=
    fun h => no ⟨a, d, ha, hd, le, h.1, h.2⟩
  revert h
  generalize χ a = u
  generalize χ (a + d) = v
  generalize χ (a + 2 * d) = w
  revert u v w b
  decide

/-- Step 3 after the reflection: 4 has the colour of 5, and 6 has the other one. -/
lemma chain {χ : ℕ → Bool} (no : ¬ Row χ 9) {b : Bool} (h5 : χ 5 = b) (h4 : χ 4 = b)
    (h6 : χ 6 = !b) : False := by
  have o := other no
  have h3 : χ 3 = !b := (o 3 1 (by decide) (by decide) (by decide) b).2.2 h4 h5
  have h9 : χ 9 = b := by simpa using (o 3 3 (by decide) (by decide) (by decide) (!b)).1 h3 h6
  have h1 : χ 1 = !b := (o 1 4 (by decide) (by decide) (by decide) b).2.2 h5 h9
  have h2 : χ 2 = b := by simpa using (o 1 1 (by decide) (by decide) (by decide) (!b)).2.1 h1 h3
  have h8 : χ 8 = !b := (o 2 3 (by decide) (by decide) (by decide) b).1 h2 h5
  have h7 : χ 7 = b := by simpa using (o 6 1 (by decide) (by decide) (by decide) (!b)).2.1 h6 h8
  have h9' : χ 9 = !b := (o 5 2 (by decide) (by decide) (by decide) b).1 h5 h7
  exact Bool.not_ne_self b (h9'.symm.trans h9)

/-- **comb.disorder.three-in-row.proof.** -/
theorem nine : (∀ χ : ℕ → Bool, Row χ 9) ∧ ∃ χ : ℕ → Bool, ¬ Row χ 8 := by
  refine ⟨fun χ => ?_, eight, eight_free⟩
  by_contra no
  have o := other no
  -- the colour of 5 is called red
  obtain ⟨b, h5⟩ : ∃ b, χ 5 = b := ⟨_, rfl⟩
  by_cases h4 : χ 4 = b <;> by_cases h6 : χ 6 = b
  · -- 4 and 6 both red
    exact no ⟨4, 1, by decide, by decide, by decide, h4.trans h5.symm, h5.trans h6.symm⟩
  · exact chain no h5 h4 (Bool.eq_not_of_ne h6)
  · exact chain (χ := fun x => χ (10 - x)) (fun h => no h.reflect) h5 h6 (Bool.eq_not_of_ne h4)
  · -- Step 2: 4 and 6 both blue
    have b4 := Bool.eq_not_of_ne h4
    have b6 := Bool.eq_not_of_ne h6
    have h2 : χ 2 = b := by simpa using (o 2 2 (by decide) (by decide) (by decide) (!b)).2.2 b4 b6
    have h8 : χ 8 = b := by simpa using (o 4 2 (by decide) (by decide) (by decide) (!b)).1 b4 b6
    exact no ⟨2, 3, by decide, by decide, by decide, h2.trans h5.symm, h5.trans h8.symm⟩

/-! ## Three blocks with equal gaps -/

/-- The block `B_i = {5i - 4, …, 5i}`. -/
def block (i : ℕ) : Finset ℕ := Icc (5 * i - 4) (5 * i)

/-- The number at the place `p + 1` of the block `B_i`. -/
def at' (i : ℕ) (p : ℕ) : ℕ := 5 * i - 4 + p

lemma at_mem {i p : ℕ} (hi : 1 ≤ i) (hp : p < 5) : at' i p ∈ block i := by
  simp only [at', block, mem_Icc]
  omega

/-- **comb.disorder.three-blocks.proof.** -/
theorem blocks (χ : ℕ → Bool) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ z ≤ 325 ∧ y - x = z - y ∧ χ x = χ y ∧ χ y = χ z ∧
      ((∃ i, 1 ≤ i ∧ i ≤ 65 ∧ x ∈ block i ∧ y ∈ block i ∧ z ∈ block i) ∨
        ∃ i j k, 1 ≤ i ∧ i < j ∧ j < k ∧ k ≤ 65 ∧ j - i = k - j ∧
          x ∈ block i ∧ y ∈ block j ∧ z ∈ block k) := by
  -- Step 1: two of the first 33 blocks have the same pattern
  obtain ⟨i, j, hi, ij, hj, same⟩ : ∃ i j, 1 ≤ i ∧ i < j ∧ j ≤ 33 ∧
      ∀ p < 5, χ (at' i p) = χ (at' j p) := by
    let e : (Fin 5 → Bool) ≃ Fin 32 := Fintype.equivFinOfCardEq (by simp)
    let pattern (i : ℕ) (p : Fin 5) : Bool := χ (at' i p)
    obtain ⟨b, T, big, h⟩ := (Ramsey.Pigeonhole.pigeonhole (α := Icc 1 33)).1 1 32 (by decide)
      (fun i => e (pattern i)) ⟨univ, by simp⟩
    obtain ⟨u, hu, v, hv, ne⟩ := one_lt_card.mp big
    have eq : pattern u = pattern v := e.injective ((h u hu).trans (h v hv).symm)
    have ru := mem_Icc.mp u.property
    have rv := mem_Icc.mp v.property
    rcases lt_or_gt_of_ne (fun h => ne (Subtype.ext h)) with l | l
    · exact ⟨u, v, ru.1, l, rv.2, fun p hp => congrFun eq ⟨p, hp⟩⟩
    · exact ⟨v, u, rv.1, l, ru.2, fun p hp => (congrFun eq ⟨p, hp⟩).symm⟩
  obtain ⟨k, hk⟩ : ∃ k, k = 2 * j - i := ⟨_, rfl⟩
  have k65 : k ≤ 65 := by omega
  -- Step 2: places `a < b` with one colour among the first three
  obtain ⟨a, b, ab, hb, eq⟩ : ∃ a b, a < b ∧ b < 3 ∧ χ (at' i a) = χ (at' i b) := by
    by_contra! h
    have h1 := h 0 1 (by decide) (by decide)
    have h2 := h 0 2 (by decide) (by decide)
    have h3 := h 1 2 (by decide) (by decide)
    revert h1 h2 h3
    generalize χ (at' i 0) = u
    generalize χ (at' i 1) = v
    generalize χ (at' i 2) = w
    revert u v w
    decide
  obtain ⟨c, hc⟩ : ∃ c, c = 2 * b - a := ⟨_, rfl⟩
  have c5 : c < 5 := by omega
  by_cases red : χ (at' i c) = χ (at' i b)
  · refine ⟨at' i a, at' i b, at' i c, ?_, ?_, ?_, ?_, ?_, eq, red.symm, .inl ⟨i, hi, by omega,
      at_mem hi (by omega), at_mem hi (by omega), at_mem hi c5⟩⟩ <;> unfold at' <;> omega
  -- Step 3: the place `c` in the block `B_k`
  by_cases last : χ (at' k c) = χ (at' i b)
  · refine ⟨at' i a, at' j b, at' k c, ?_, ?_, ?_, ?_, ?_, eq.trans (same b (by omega)),
      (same b (by omega)).symm.trans last.symm, .inr ⟨i, j, k, hi, ij, by omega, k65, by omega,
      at_mem hi (by omega), at_mem (by omega) (by omega), at_mem (by omega) c5⟩⟩ <;>
      unfold at' <;> omega
  · have blue : χ (at' i c) = χ (at' k c) :=
      (Bool.eq_not_of_ne red).trans (Bool.eq_not_of_ne last).symm
    refine ⟨at' i c, at' j c, at' k c, ?_, ?_, ?_, ?_, ?_, same c c5,
      (same c c5).symm.trans blue, .inr ⟨i, j, k, hi, ij, by omega, k65, by omega,
      at_mem hi c5, at_mem (by omega) c5, at_mem (by omega) c5⟩⟩ <;>
      unfold at' <;> omega

/-! ## The step gets the colour too -/

/-- The numbers `d, a, a + d, …, a + (k-1)d` have one colour and are at most `N`. -/
def Stepped {α : Type} (k N : ℕ) (χ : ℕ → α) : Prop :=
  ∃ a d : ℕ, 1 ≤ a ∧ 1 ≤ d ∧ d ≤ N ∧ ∀ i < k, a + i * d ≤ N ∧ χ (a + i * d) = χ d

/-- The induction on the number of colours that occur on `1, …, N`. -/
lemma step_colours {α : Type} [Fintype α] [DecidableEq α] {k : ℕ} (hk : 2 ≤ k) (c : ℕ)
    (hc : 1 ≤ c) : ∃ N, ∀ (χ : ℕ → α) (S : Finset α), S.card = c →
      (∀ x, 1 ≤ x → x ≤ N → χ x ∈ S) → Stepped k N χ := by
  induction c, hc using Nat.le_induction with
  | base =>
    -- Step 1
    refine ⟨k, fun χ S one mem => ⟨1, 1, le_rfl, le_rfl, by omega, fun i hi => ⟨by omega, ?_⟩⟩⟩
    obtain ⟨r, rfl⟩ := card_eq_one.mp one
    exact (mem_singleton.mp (mem _ (by omega) (by omega))).trans
      (mem_singleton.mp (mem 1 le_rfl (by omega))).symm
  | succ c hc ih =>
    obtain ⟨M, hM⟩ := ih
    -- Step 2: a row with `(k-1)M + 1` terms
    obtain ⟨N, hN⟩ := Ramsey.HalesJewett.progression ((k - 1) * M + 1) (Nat.succ_pos _) α
    refine ⟨N, fun χ S size mem => ?_⟩
    obtain ⟨a, d, ha, hd, row⟩ := hN χ
    have Md : M * d < N := by
      have last := (row ((k - 1) * M) (Nat.lt_succ_self _)).1
      have : 1 * (M * d) ≤ (k - 1) * (M * d) := Nat.mul_le_mul_right _ (by omega)
      rw [mul_assoc] at last
      omega
    -- Step 3
    by_cases red : ∃ j, 1 ≤ j ∧ j ≤ M ∧ χ (j * d) = χ a
    · obtain ⟨j, hj, jM, e⟩ := red
      have small : j * d ≤ M * d := Nat.mul_le_mul_right _ jM
      refine ⟨a, j * d, ha, Nat.mul_pos hj hd, by omega, fun i hi => ?_⟩
      have h := row (i * j) (Nat.lt_succ_of_le (Nat.mul_le_mul (by omega) jM))
      rw [mul_assoc] at h
      exact ⟨h.1, h.2.trans e.symm⟩
    · push Not at red
      have aN : a ≤ N := by simpa using (row 0 (Nat.succ_pos _)).1
      obtain ⟨a', d', ha', hd', le, h⟩ := hM (fun j => χ (j * d)) (S.erase (χ a))
        (by rw [card_erase_of_mem (mem a ha aN), size]; rfl)
        (fun j hj jM => mem_erase.mpr ⟨red j hj jM, mem _ (Nat.mul_pos hj hd)
          ((Nat.mul_le_mul_right _ jM).trans Md.le)⟩)
      refine ⟨a' * d, d' * d, Nat.mul_pos ha' hd, Nat.mul_pos hd' hd,
        (Nat.mul_le_mul_right _ le).trans Md.le, fun i hi => ?_⟩
      rw [show a' * d + i * (d' * d) = (a' + i * d') * d by ring]
      exact ⟨(Nat.mul_le_mul_right _ (h i hi).1).trans Md.le, (h i hi).2⟩

/-- **x.comb.disorder.steps.solution.** -/
theorem steps (k c : ℕ) (hk : 2 ≤ k) (hc : 1 ≤ c) :
    ∃ N : ℕ, ∀ χ : ℕ → Fin c, ∃ a d : ℕ, 1 ≤ a ∧ 1 ≤ d ∧ d ≤ N ∧
      ∀ i < k, a + i * d ≤ N ∧ χ (a + i * d) = χ d := by
  obtain ⟨N, h⟩ := step_colours (α := Fin c) hk c hc
  exact ⟨N, fun χ => h χ univ (by simp) fun _ _ _ => mem_univ _⟩

end Arche.Lessons.Next.N7Ramsey.Rows
