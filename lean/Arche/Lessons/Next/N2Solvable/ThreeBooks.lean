import Arche.Lessons.Next.N2Solvable.FiveObjects

/-!
# Three books are enough if one walks longer

The solution of x.grp.layers.three-books, with the programs of grp.layers.five-objects. The books
are `0, 1, 2`, and a program moves the books if its value moves at least one of them.
-/

namespace Arche.Lessons.Next.N2Solvable.ThreeBooks
open Equiv Equiv.Perm
open Arche.Lessons.Next.N2Solvable.FiveObjects

/-- The permutation moves at least one book. -/
def Moves {n : ℕ} (s : Perm (Fin n)) : Prop := ∃ b, s b ≠ b

lemma moves_iff {n : ℕ} (s : Perm (Fin n)) : Moves s ↔ s ≠ 1 := by
  rw [Moves, ne_eq, Perm.ext_iff, not_forall]; rfl

/-- A program that has a value other than `e` exactly if all switches are on. -/
lemma moves_exactly {n m : ℕ} {P : Program (Perm (Fin m)) (Fin n)} {s : Perm (Fin m)}
    (h : ComputesAnd P s) (hs : s ≠ 1) (x : Fin n → Bool) :
    Moves (value P x) ↔ ∀ i, x i = true := by
  rw [moves_iff]
  constructor
  · intro hx
    by_contra! off
    obtain ⟨i, hi⟩ := off
    exact hx ((h x).2 ⟨i, by simpa using hi⟩)
  · intro on
    rwa [(h x).1 on]

/-- Step 1. The four triples, with `σ = (0 1)` and `τ = (0 2)`. -/
def four : Program (Perm (Fin 3)) (Fin 2) :=
  [(0, swap 0 1, 1), (1, swap 0 2, 1), (0, (swap 0 1)⁻¹, 1), (1, (swap 0 2)⁻¹, 1)]

/-- Step 1. `σ τ σ⁻¹ τ⁻¹ = (σ τ)²`, and `σ τ` is a cycle of three letters. -/
lemma square : (swap 0 1 * swap 0 2 * (swap 0 1)⁻¹ * (swap 0 2)⁻¹ : Perm (Fin 3)) =
    (swap 0 1 * swap 0 2) * (swap 0 1 * swap 0 2) ∧
    (swap 0 1 * swap 0 2 : Perm (Fin 3)).IsThreeCycle :=
  ⟨by simp only [swap_inv, mul_assoc], isThreeCycle_swap_mul_swap_same (by decide) (by decide)
    (by decide)⟩

/-- Step 1. The value of the four triples. -/
lemma four_value : ComputesAnd four ((swap 0 1 * swap 0 2) * (swap 0 1 * swap 0 2)) := by
  intro x
  constructor
  · intro on
    simp only [four, value_cons, value_nil, on, ite_true, mul_one, ← square.1, mul_assoc]
  · rintro ⟨i, hi⟩
    fin_cases i
    · have h : x 0 = false := hi
      by_cases h1 : x 1 = true <;> simp [four, h, h1]
    · have h : x 1 = false := hi
      by_cases h0 : x 0 = true <;> simp [four, h, h0]

/-- Step 2. In `S₃` a transposition `τ` turns `ρ⁻¹` into `ρ`. -/
lemma turn {ρ : Perm (Fin 3)} (h : ρ.IsThreeCycle) : swap 0 1 * ρ⁻¹ * (swap 0 1)⁻¹ = ρ := by
  have all : ∀ ρ : Perm (Fin 3), Perm.sign ρ = 1 → swap 0 1 * ρ⁻¹ * (swap 0 1)⁻¹ = ρ := by decide
  exact all ρ h.sign

/-- Step 2. Run `P`, `(n + 1, τ, e)`, `P⁻¹`, `(n + 1, τ⁻¹, e)`. -/
def longer {n : ℕ} (P : Program (Perm (Fin 3)) (Fin n)) : Program (Perm (Fin 3)) (Fin (n + 1)) :=
  relabel Fin.castSucc P ++ [(Fin.last n, swap 0 1, 1)] ++ inverse (relabel Fin.castSucc P) ++
    [(Fin.last n, (swap 0 1)⁻¹, 1)]

lemma longer_length {n : ℕ} (P : Program (Perm (Fin 3)) (Fin n)) :
    (longer P).length = 2 * P.length + 2 := by
  simp only [longer, inverse, List.length_append, List.length_reverse, List.length_map,
    length_relabel, List.length_singleton]
  ring

/-- Step 2. One more switch. -/
lemma longer_value {n : ℕ} {P : Program (Perm (Fin 3)) (Fin n)} {ρ : Perm (Fin 3)}
    (hρ : ρ.IsThreeCycle) (h : ComputesAnd P ρ) : ComputesAnd (longer P) (ρ * ρ) := by
  intro x
  have v : value (longer P) x = value P (x ∘ Fin.castSucc) *
      (if x (Fin.last n) = true then swap 0 1 else 1) * (value P (x ∘ Fin.castSucc))⁻¹ *
      (if x (Fin.last n) = true then (swap 0 1)⁻¹ else 1) := by
    simp only [longer, value_append, value_inverse, value_relabel, value_cons, value_nil, mul_one]
  constructor
  · intro on
    rw [v, (h (x ∘ Fin.castSucc)).1 fun i => on _, ite_eq_left (on _), ite_eq_left (on _), mul_assoc ρ, mul_assoc ρ, turn hρ]
  · rintro ⟨i, hi⟩
    rw [v]
    refine Fin.lastCases (fun hi => ?_) (fun j hj => ?_) i hi
    · rw [ite_eq_right (by simp [hi]), ite_eq_right (by simp [hi])]; group
    · rw [(h (x ∘ Fin.castSucc)).2 ⟨j, hj⟩]
      split_ifs <;> group

/-- Step 2. The induction, with `L₂ = 4` and `L_{n+1} = 2 L_n + 2`. -/
theorem add_switches (n : ℕ) (hn : 2 ≤ n) : ∃ (P : Program (Perm (Fin 3)) (Fin n))
    (ρ : Perm (Fin 3)), P.length = 3 * 2 ^ (n - 1) - 2 ∧ ρ.IsThreeCycle ∧ ComputesAnd P ρ := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨four, _, rfl, square.2.isThreeCycle_sq, four_value⟩
  | succ n hn ih =>
    obtain ⟨P, ρ, l, hρ, c⟩ := ih
    refine ⟨longer P, ρ * ρ, ?_, hρ.isThreeCycle_sq, longer_value hρ c⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [longer_length, l]
    simp only [Nat.add_sub_cancel]
    have := Nat.one_le_two_pow (n := m)
    rw [pow_succ 2 m]; omega

/-- Step 3. `S₂` is commutative, so two books are not enough. -/
theorem two_books (P : Program (Perm (Fin 2)) (Fin 2)) :
    ¬ ∀ x, Moves (value P x) ↔ ∀ i, x i = true := by
  intro h
  let _ : CommGroup (Perm (Fin 2)) :=
    { (inferInstance : Group (Perm (Fin 2))) with mul_comm := by decide }
  have still : ∀ x : Fin 2 → Bool, (∃ i, x i = false) → value P x = 1 := by
    rintro x ⟨i, hi⟩
    by_contra hx
    have := (h x).1 ((moves_iff _).2 hx) i
    rw [hi] at this
    exact Bool.false_ne_true this
  exact (moves_iff _).1 ((h fun _ => true).2 fun _ => rfl) (commutative P still)

/-- Step 4. `A₃` is commutative. -/
lemma even_commute (α β : Perm (Fin 3)) (hα : sign α = 1) (hβ : sign β = 1) :
    α * β * α⁻¹ * β⁻¹ = 1 := by
  have all : ∀ α β : Perm (Fin 3), sign α = 1 → sign β = 1 → α * β * α⁻¹ * β⁻¹ = 1 := by decide
  exact all α β hα hβ

/-- Step 4. A commutator lies in `A₃`. -/
lemma sign_join {n : ℕ} (P Q : Program (Perm (Fin 3)) (Fin n)) (x : Fin n → Bool) :
    sign (value (join P Q) x) = 1 := by
  rw [value_join]; simp [mul_comm, mul_left_comm]

/-- Step 4. If the programs for the halves are themselves joined, the joined program never moves a
book. -/
theorem joined_twice {n : ℕ} (A B C D : Program (Perm (Fin 3)) (Fin n)) (x : Fin n → Bool) :
    value (join (join A B) (join C D)) x = 1 := by
  rw [value_join]; exact even_commute _ _ (sign_join A B x) (sign_join C D x)

/-- The signs of a program. -/
lemma sign_value {n : ℕ} (P : Program (Perm (Fin 3)) (Fin n)) (x : Fin n → Bool) :
    sign (value P x) = value (P.map fun t => (t.1, sign t.2.1, sign t.2.2)) x := by
  induction P with
  | nil => simp
  | cons t P ih => rw [value_cons, map_mul, ih, List.map_cons, value_cons, apply_ite sign]

/-- Every program for two switches that rests if one of them is off has its values in `A₃`: its
signs are a program over a commutative group. -/
lemma sign_and (P : Program (Perm (Fin 3)) (Fin 2))
    (h : ∀ x : Fin 2 → Bool, (∃ i, x i = false) → value P x = 1) (x : Fin 2 → Bool) :
    sign (value P x) = 1 := by
  by_cases hx : ∃ i, x i = false
  · rw [h x hx, Perm.sign_one]
  · have on : x = fun _ => true := by
      funext i; by_contra c; exact hx ⟨i, by simpa using c⟩
    rw [on, sign_value]
    refine commutative _ fun y hy => ?_
    rw [← sign_value, h y hy, Perm.sign_one]

/-- Hence the method fails for four switches whatever the programs for the halves are. -/
theorem halves_fail (P Q : Program (Perm (Fin 3)) (Fin 2))
    (hP : ∀ x : Fin 2 → Bool, (∃ i, x i = false) → value P x = 1)
    (hQ : ∀ x : Fin 2 → Bool, (∃ i, x i = false) → value Q x = 1) (x : Fin 4 → Bool) :
    value (join (relabel (Fin.castAdd 2) P) (relabel (Fin.natAdd 2) Q)) x = 1 := by
  rw [value_join, value_relabel, value_relabel]
  exact even_commute _ _ (sign_and P hP _) (sign_and Q hQ _)

/-- Atom: `x.grp.layers.three-books.solution`. Parts (a), (b), (c), and (d) in three sentences:
joined programs for the halves, any programs for the halves of four switches, and the contrast with
five letters. -/
theorem three_books :
    (four.length = 4 ∧ ∀ x, Moves (value four x) ↔ x 0 = true ∧ x 1 = true) ∧
    (∀ n : ℕ, 2 ≤ n → ∃ P : Program (Perm (Fin 3)) (Fin n), P.length = 3 * 2 ^ (n - 1) - 2 ∧
      ∀ x, Moves (value P x) ↔ ∀ i, x i = true) ∧
    (¬ ∃ P : Program (Perm (Fin 2)) (Fin 2), ∀ x, Moves (value P x) ↔ ∀ i, x i = true) ∧
    ((∀ (n : ℕ) (A B C D : Program (Perm (Fin 3)) (Fin n)) (x : Fin n → Bool),
        value (join (join A B) (join C D)) x = 1) ∧
      (∀ P Q : Program (Perm (Fin 3)) (Fin 2),
        (∀ x : Fin 2 → Bool, (∃ i, x i = false) → value P x = 1) →
        (∀ x : Fin 2 → Bool, (∃ i, x i = false) → value Q x = 1) → ∀ x : Fin 4 → Bool,
        value (join (relabel (Fin.castAdd 2) P) (relabel (Fin.natAdd 2) Q)) x = 1) ∧
      ∀ σ : Perm (Fin 5), σ.IsThreeCycle → ∃ α β : Perm (Fin 5), α.IsThreeCycle ∧
        β.IsThreeCycle ∧ σ = α * β * α⁻¹ * β⁻¹) := by
  refine ⟨⟨rfl, fun x => ?_⟩, fun n hn => ?_, fun ⟨P, h⟩ => two_books P h,
    fun _ => joined_twice, halves_fail, cycle_commutator⟩
  · rw [moves_exactly four_value square.2.isThreeCycle_sq.ne_one, Fin.forall_fin_two]
  · obtain ⟨P, ρ, l, hρ, c⟩ := add_switches n hn
    exact ⟨P, l, moves_exactly c hρ.ne_one⟩

end Arche.Lessons.Next.N2Solvable.ThreeBooks
