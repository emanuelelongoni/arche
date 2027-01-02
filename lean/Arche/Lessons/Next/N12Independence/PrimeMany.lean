import Arche.Lessons.Next.N12Independence.FiniteShared

/-! Independent events among `n` equally likely outcomes. -/

noncomputable section
namespace Arche.Lessons.Next.N12Independence.PrimeMany
open Finset Arche.Lessons.FiniteChance.Space Arche.Lessons.Next.N12Independence.FiniteShared
open scoped Classical

variable {Ω : Type} [Fintype Ω] [Nonempty Ω]

/-- Step 1. The empty event and the certain event are independent of every event. -/
theorem trivial_events (B : Ω → Prop) :
    IndepEvents (uniform Ω) (fun _ => False) B ∧ IndepEvents (uniform Ω) (fun _ => True) B := by
  rw [indep_uniform, indep_uniform]
  constructor <;> simp

/-- Step 2. Among a prime number of outcomes one of two independent events is empty or certain. -/
theorem prime_outcomes (hp : (Fintype.card Ω).Prime) (A B : Ω → Prop)
    (h : IndepEvents (uniform Ω) A B) :
    ((∀ i, ¬ A i) ∨ ∀ i, A i) ∨ ((∀ i, ¬ B i) ∨ ∀ i, B i) := by
  rw [indep_uniform] at h
  -- a number of outcomes that `n` divides is `0` or `n`
  have ends (C : Ω → Prop) (d : Fintype.card Ω ∣ #{i | C i}) : (∀ i, ¬ C i) ∨ ∀ i, C i := by
    have le : #{i | C i} ≤ Fintype.card Ω := card_le_univ _
    rcases Nat.eq_zero_or_pos #{i | C i} with z | pos
    · left
      intro i hi
      have : i ∈ ({i | C i} : Finset Ω) := by simp [hi]
      rw [card_eq_zero.mp z] at this
      simp at this
    · right
      have all := (card_eq_iff_eq_univ _).mp (le.antisymm (Nat.le_of_dvd pos d))
      intro i
      have : i ∈ ({i | C i} : Finset Ω) := by rw [all]; exact mem_univ i
      simpa using this
  exact ((hp.dvd_mul).mp ⟨_, h.symm⟩).imp (ends A) (ends B)

/-- Step 3. A column and a row of a rectangle with `a` columns and `b` rows. -/
theorem rectangle {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (e : Ω ≃ Fin a × Fin b)
    (c : Fin a) (r : Fin b) :
    IndepEvents (uniform Ω) (fun i => (e i).1 = c) (fun i => (e i).2 = r) ∧
      P (uniform Ω) (fun i => (e i).1 = c) = 1 / a ∧
      P (uniform Ω) (fun i => (e i).2 = r) = 1 / b := by
  have size : Fintype.card Ω = a * b := by simp [Fintype.card_congr e]
  have move (C : Fin a × Fin b → Prop) [DecidablePred C] : #{i | C (e i)} = #{x | C x} :=
    card_bij (fun i _ => e i) (by simp) (fun i _ j _ h => e.injective h)
      fun x hx => ⟨e.symm x, by simpa using hx, by simp⟩
  -- the column has `b` outcomes, the row has `a`, and they meet in one
  have column : #{i | (e i).1 = c} = b := by
    rw [move fun x => x.1 = c]
    have : ({x | x.1 = c} : Finset (Fin a × Fin b)) = {c} ×ˢ univ := by
      ext ⟨u, v⟩
      simp only [mem_filter, mem_univ, true_and, mem_product, mem_singleton, and_true]
    rw [this, card_product]; simp
  have row : #{i | (e i).2 = r} = a := by
    rw [move fun x => x.2 = r]
    have : ({x | x.2 = r} : Finset (Fin a × Fin b)) = univ ×ˢ {r} := by
      ext ⟨u, v⟩
      simp only [mem_filter, mem_univ, true_and, mem_product, mem_singleton]
    rw [this, card_product]; simp
  have meet : #{i | (e i).1 = c ∧ (e i).2 = r} = 1 := by
    rw [move fun x => x.1 = c ∧ x.2 = r, card_eq_one]
    exact ⟨(c, r), by ext; simp [Prod.ext_iff]⟩
  have a0 : (a : ℝ) ≠ 0 := by positivity
  have b0 : (b : ℝ) ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [indep_uniform, size, meet, column, row]; ring
  · rw [P_uniform, column, size]; push_cast; field_simp
  · rw [P_uniform, row, size]; push_cast; field_simp

/-- Step 4. On any finite probability space only the chances `0` and `1` allow an event to be
independent of itself. -/
theorem itself {Ω : Type} [Fintype Ω] (p : Law Ω) (A : Ω → Prop) :
    IndepEvents p A A ↔ P p A = 0 ∨ P p A = 1 := by
  rw [indepEvents_iff]
  simp only [and_self]
  constructor
  · intro h
    have : P p A * (P p A - 1) = 0 := by linarith
    exact (mul_eq_zero.mp this).imp id fun h => by linarith
  · rintro (h | h) <;> rw [h] <;> norm_num

/-- x.prob.independence.prime-many.solution. Parts (a), (b), (c), (d), for `n ≥ 2` equally likely
outcomes; in (d) the weights are arbitrary. -/
theorem primeMany (n : ℕ) (_ : 2 ≤ n) (size : Fintype.card Ω = n) :
    (∀ B : Ω → Prop, IndepEvents (uniform Ω) (fun _ => False) B ∧
      IndepEvents (uniform Ω) (fun _ => True) B) ∧
    (n.Prime → ∀ A B : Ω → Prop, IndepEvents (uniform Ω) A B →
      ((∀ i, ¬ A i) ∨ ∀ i, A i) ∨ ((∀ i, ¬ B i) ∨ ∀ i, B i)) ∧
    (∀ a b : ℕ, 2 ≤ a → 2 ≤ b → n = a * b → ∃ A B : Ω → Prop, IndepEvents (uniform Ω) A B ∧
      P (uniform Ω) A = 1 / a ∧ P (uniform Ω) B = 1 / b) ∧
    ∀ (Ω' : Type) [Fintype Ω'] (p : Law Ω') (A : Ω' → Prop),
      IndepEvents p A A ↔ P p A = 0 ∨ P p A = 1 := by
  refine ⟨trivial_events, fun hp => prime_outcomes (size ▸ hp), fun a b ha hb h => ?_,
    fun Ω' _ p A => itself p A⟩
  have e : Ω ≃ Fin a × Fin b := Fintype.equivOfCardEq (by simp [size, h])
  exact ⟨_, _, rectangle ha hb e ⟨0, by omega⟩ ⟨0, by omega⟩⟩

end Arche.Lessons.Next.N12Independence.PrimeMany
