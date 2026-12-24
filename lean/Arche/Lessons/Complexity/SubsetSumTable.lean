import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Tactic

/-!
# The table of all sums

Step 3: the procedure that finds the sets `S₀, S₁, …, S_r` of all sums `≤ s`, with a count of its
additions and comparisons.
-/

namespace Arche.Lessons.Complexity.SubsetSumTable

open Function

/-! ### Procedures with a count -/

/-- A result together with the number of additions and comparisons that were made. -/
def Count (α : Type) := α × ℕ

instance : Monad Count where
  pure a := (a, 0)
  bind x f := ((f x.1).1, x.2 + (f x.1).2)

def Count.result {α : Type} (x : Count α) : α := x.1
def Count.cost {α : Type} (x : Count α) : ℕ := x.2

/-- One addition. -/
def plus (a b : ℕ) : Count ℕ := (a + b, 1)
/-- One comparison. -/
def le (a b : ℕ) : Count Bool := (decide (a ≤ b), 1)

section
variable {α β : Type}
@[simp] lemma result_pure (a : α) : (pure a : Count α).result = a := rfl
@[simp] lemma cost_pure (a : α) : (pure a : Count α).cost = 0 := rfl
@[simp] lemma result_bind (x : Count α) (f : α → Count β) :
    (x >>= f).result = (f x.result).result := rfl
@[simp] lemma cost_bind (x : Count α) (f : α → Count β) :
    (x >>= f).cost = x.cost + (f x.result).cost := rfl
@[simp] lemma result_plus (a b : ℕ) : (plus a b).result = a + b := rfl
@[simp] lemma cost_plus (a b : ℕ) : (plus a b).cost = 1 := rfl
@[simp] lemma result_le (a b : ℕ) : (le a b).result = decide (a ≤ b) := rfl
@[simp] lemma cost_le (a b : ℕ) : (le a b).cost = 1 := rfl
end

/-! ### The procedure

A set of numbers `≤ s` is a table of truth values. -/

/-- Mark `x + a` in the new table if `x` is marked in the old one and `x + a ≤ s`. -/
def mark (a s x : ℕ) (old new : ℕ → Bool) : Count (ℕ → Bool) :=
  if old x then do
    let y ← plus x a
    if ← le y s then pure (update new y true) else pure new
  else pure new

/-- The loop `while x ≤ s`: treat `x` and go to `x + 1`. The first argument bounds the number of
passes; it is chosen so large that the loop is ended by the comparison. -/
def loop (a s : ℕ) (old : ℕ → Bool) : ℕ → ℕ → (ℕ → Bool) → Count (ℕ → Bool)
  | 0, _, new => pure new
  | n + 1, x, new => do
    if ← le x s then
      let new' ← mark a s x old new
      let x' ← plus x 1
      loop a s old n x' new'
    else pure new

/-- From `S_{i-1}` to `S_i` with the number `a = a_i`. -/
def next (a s : ℕ) (S : ℕ → Bool) : Count (ℕ → Bool) := loop a s S (s + 2) 0 S

/-- The tables for all given numbers, one after the other. -/
def fill (s : ℕ) : List ℕ → (ℕ → Bool) → Count (ℕ → Bool)
  | [], S => pure S
  | a :: as, S => do
    let S' ← next a s S
    fill s as S'

/-- The table method: begin with `S₀ = {0}` and look up `s` in the last table. -/
def decideSum (as : List ℕ) (s : ℕ) : Count Bool := do
  let S ← fill s as fun x => x == 0
  pure (S s)

/-! ### It is correct -/

lemma mark_result (a s x y : ℕ) (old new : ℕ → Bool) : (mark a s x old new).result y = true ↔
    new y = true ∨ old x = true ∧ x + a ≤ s ∧ y = x + a := by
  unfold mark
  by_cases h : old x = true
  · by_cases h' : x + a ≤ s
    · by_cases e : y = x + a
      · simp [h, h', e]
      · simp [h, h', e]
    · simp [h, h']
  · simp [h]

lemma loop_result (a s : ℕ) (old : ℕ → Bool) (y : ℕ) : ∀ (n x : ℕ) (new : ℕ → Bool), s < x + n →
    ((loop a s old n x new).result y = true ↔
      new y = true ∨ ∃ z, x ≤ z ∧ old z = true ∧ z + a ≤ s ∧ y = z + a) := by
  intro n
  induction n with
  | zero =>
    intro x new h
    simp only [loop, result_pure]
    exact ⟨.inl, fun h' => h'.elim id fun ⟨z, _, _, _, _⟩ => by omega⟩
  | succ n ih =>
    intro x new h
    by_cases hx : x ≤ s
    · simp only [loop, result_bind, result_le, hx, decide_true, ite_true, result_plus]
      rw [ih _ _ (by omega), mark_result, or_assoc]
      refine or_congr_right ⟨?_, ?_⟩
      · rintro (⟨h₁, h₂⟩ | ⟨z, h₁, h₂⟩)
        exacts [⟨x, le_rfl, h₁, h₂⟩, ⟨z, by omega, h₂⟩]
      · rintro ⟨z, h₁, h₂⟩
        obtain rfl | h₃ := h₁.eq_or_lt
        exacts [.inl h₂, .inr ⟨z, h₃, h₂⟩]
    · simp only [loop, result_bind, result_le, hx, decide_false, Bool.false_eq_true, ite_false,
        result_pure]
      exact ⟨.inl, fun h' => h'.elim id fun ⟨z, _, _, _, _⟩ => by omega⟩

/-- `S_i = S_{i-1} ∪ {x + a_i : x ∈ S_{i-1}, x + a_i ≤ s}`. -/
theorem next_result (a s : ℕ) (S : ℕ → Bool) (y : ℕ) : (next a s S).result y = true ↔
    S y = true ∨ ∃ x, S x = true ∧ x + a ≤ s ∧ y = x + a := by
  rw [next, loop_result _ _ _ _ _ _ _ (by omega)]; simp

lemma fill_result (s : ℕ) (as : List ℕ) : ∀ (S : ℕ → Bool), (∀ x, S x = true → x ≤ s) → ∀ y,
    (fill s as S).result y = true ↔
      y ≤ s ∧ ∃ x, S x = true ∧ ∃ zs : List ℕ, zs.Sublist as ∧ y = x + zs.sum := by
  induction as with
  | nil =>
    intro S hS y
    simp only [fill, result_pure, List.sublist_nil]
    exact ⟨fun h => ⟨hS y h, y, h, [], rfl, rfl⟩, by rintro ⟨-, x, h, _, rfl, rfl⟩; exact h⟩
  | cons a as ih =>
    intro S hS y
    rw [fill, result_bind, ih _ fun x hx => ?_]
    · refine and_congr_right fun hy => ?_
      simp only [next_result]
      constructor
      · rintro ⟨x, h | ⟨x, h, -, rfl⟩, zs, hz, rfl⟩
        · exact ⟨x, h, zs, hz.cons a, rfl⟩
        · exact ⟨x, h, a :: zs, hz.cons_cons a, by simp [add_assoc]⟩
      · rintro ⟨x, h, zs, hz, rfl⟩
        cases hz with
        | cons _ hz => exact ⟨x, .inl h, _, hz, rfl⟩
        | cons_cons _ hz =>
          simp only [List.sum_cons] at hy
          exact ⟨x + a, .inr ⟨x, h, by omega, rfl⟩, _, hz, by simp [add_assoc]⟩
    · rcases (next_result a s S x).mp hx with h | ⟨z, _, h, rfl⟩
      exacts [hS x h, h]

/-- Parts of a list and sets of places give the same sums. -/
lemma sublist_iff (as : List ℕ) (s : ℕ) : (∃ zs : List ℕ, zs.Sublist as ∧ s = zs.sum) ↔
    ∃ I : Finset (Fin as.length), ∑ i ∈ I, as[i] = s := by
  constructor
  · rintro ⟨zs, h, rfl⟩
    obtain ⟨f, hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp h
    refine ⟨Finset.univ.map f.toEmbedding, ?_⟩
    rw [Finset.sum_map, ← Fin.sum_univ_getElem]
    exact Finset.sum_congr rfl fun i _ => (hf i).symm
  · rintro ⟨I, rfl⟩
    refine ⟨((List.finRange as.length).filter (· ∈ I)).map fun i => as[i], ?_, ?_⟩
    · have h : (List.finRange as.length).map (fun i => as[i]) = as :=
        List.ext_getElem (by simp) (by simp)
      conv_rhs => rw [← h]
      exact List.filter_sublist.map _
    · rw [← List.sum_toFinset _ ((List.nodup_finRange _).filter _)]
      exact Finset.sum_congr (by ext; simp) fun _ _ => rfl

theorem decideSum_result (as : List ℕ) (s : ℕ) : (decideSum as s).result = true ↔
    ∃ I : Finset (Fin as.length), ∑ i ∈ I, as[i] = s := by
  rw [decideSum, result_bind, result_pure, fill_result _ _ _ (by simp), ← sublist_iff]
  simp

/-! ### The count -/

lemma mark_cost (a s x : ℕ) (old new : ℕ → Bool) : (mark a s x old new).cost ≤ 2 := by
  unfold mark
  split
  · simp only [cost_bind, cost_plus, cost_le, result_plus, result_le]
    by_cases h : x + a ≤ s <;> simp [h]
  · simp

lemma loop_cost (a s : ℕ) (old : ℕ → Bool) : ∀ (n x : ℕ) (new : ℕ → Bool), x + n = s + 2 →
    n ≤ (loop a s old n x new).cost + 1 ∧ (loop a s old n x new).cost ≤ 4 * n := by
  intro n
  induction n with
  | zero => intro x new _; simp [loop]
  | succ n ih =>
    intro x new h
    by_cases hx : x ≤ s
    · simp only [loop, cost_bind, cost_le, result_le, hx, decide_true, ite_true, result_plus,
        cost_plus]
      have h₁ := ih (x + 1) (mark a s x old new).result (by omega)
      have h₂ := mark_cost a s x old new
      omega
    · simp only [loop, cost_bind, cost_le, result_le, hx, decide_false, Bool.false_eq_true,
        ite_false, cost_pure]
      omega

lemma fill_cost (s : ℕ) (as : List ℕ) : ∀ S, as.length * s ≤ (fill s as S).cost ∧
    (fill s as S).cost ≤ as.length * (4 * (s + 2)) := by
  induction as with
  | nil => simp [fill]
  | cons a as ih =>
    intro S
    have h₁ := loop_cost a s S (s + 2) 0 S (by omega)
    have h₂ := ih (next a s S).result
    simp only [fill, cost_bind, List.length_cons, add_mul, one_mul] at *
    unfold next at *
    omega

/-- At most `12 r s` additions and comparisons, and at least `r s`. -/
theorem decideSum_cost (as : List ℕ) {s : ℕ} (hs : 0 < s) :
    as.length * s ≤ (decideSum as s).cost ∧ (decideSum as s).cost ≤ 12 * as.length * s := by
  have h := fill_cost s as fun x => x == 0
  rw [decideSum, cost_bind, cost_pure, add_zero]
  refine ⟨h.1, h.2.trans ?_⟩
  have : 4 * (s + 2) ≤ 12 * s := by omega
  calc _ ≤ as.length * (12 * s) := Nat.mul_le_mul_left _ this
    _ = _ := by ring

end Arche.Lessons.Complexity.SubsetSumTable
