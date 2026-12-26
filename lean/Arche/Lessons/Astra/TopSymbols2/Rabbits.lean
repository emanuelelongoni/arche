import Arche.Lessons.Symbolic.Substitution
import Mathlib.NumberTheory.Real.GoldenRatio

namespace Arche.Lessons.Astra.TopSymbols2.Rabbits
open Arche.Lessons.Symbolic.Words Arche.Lessons.Symbolic.Substitution
open Real

/-- False denotes the letter 0, true denotes 1. -/
def rabbit : Bool → List Bool
  | false => [false, true]
  | true => [false]

def pair (_ : Bool) : List Bool := [false, true]

lemma nonempty : ∀ b, rabbit b ≠ [] := by decide
lemma primitive : Primitive rabbit := ⟨2, by decide, by decide⟩

lemma recur (n : ℕ) :
    pow rabbit (n+2) false = pow rabbit (n+1) false ++ pow rabbit n false := by
  rw [Arche.Lessons.Symbolic.Words.pow_add (n+1) 1]
  change [false,true].flatMap (pow rabbit (n+1)) = _
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [Arche.Lessons.Symbolic.Words.pow_add n 1 true]
  exact congrArg (pow rabbit (n+1) false ++ ·) (List.flatMap_singleton _ _)

lemma length (n : ℕ) : (pow rabbit n false).length = Nat.fib (n+2) := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n h k =>
    rw [recur, List.length_append, h, k, Nat.fib_add_two (n := n+2), add_comm]

lemma grows (n : ℕ) : n < (pow rabbit n false).length := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [length] at ih ⊢
    exact lt_of_le_of_lt (Nat.succ_le_of_lt ih) (Nat.fib_add_two_strictMono n.lt_succ_self)

lemma fixed : ∃! x, image rabbit x = x := by
  have pref (n : ℕ) : pow rabbit n false <+: pow rabbit (n+1) false := by
    cases n with
    | zero => exact ⟨[true],rfl⟩
    | succ n => rw [recur]; exact List.prefix_append _ _
  let x (n : ℕ) := (pow rabbit (n+1) false).getD n false
  have hx (n : ℕ) : word x 0 (pow rabbit n false).length = pow rabbit n false :=
    prefix_limit (W := fun j => pow rabbit j false) pref (fun j => j.lt_succ_self.trans (grows _)) false n
  refine ⟨x, ?_, ?_⟩
  · apply eq_of_words
    intro n
    refine ⟨_, n.lt_succ_self.trans (grows (n+1)), ?_⟩
    have e := image_spec nonempty x (pow rabbit n false).length
    rw [hx] at e
    rw [hx, pow, Function.iterate_succ_apply']
    exact e
  · intro y hy
    have first : y 0 = false := by
      conv_lhs => rw [← hy]
      simp only [image, word_succ', word_zero, act, List.flatMap_singleton]
      cases y 0 <;> rfl
    apply eq_of_words
    intro n
    refine ⟨_, grows n, ?_⟩
    have e := iter_image_spec nonempty y n 1
    rw [Function.iterate_fixed hy, show word y 0 1 = [false] by
      rw [word_succ', word_zero, first]] at e
    rw [hx]
    exact e

noncomputable def v : Bool → ℝ
  | false => 1 / goldenRatio
  | true => 1 / goldenRatio^2

lemma eigen : IsFreqVector rabbit v := by
  have hp := goldenRatio_pos
  have sum : 1 / goldenRatio + 1 / goldenRatio^2 = 1 := by
    field_simp
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]
  refine ⟨?_, ?_, goldenRatio, ?_⟩
  · intro a
    cases a <;> simp only [v] <;> positivity
  · simpa [Fintype.sum_bool,v,add_comm] using sum
  · funext i
    cases i <;> norm_num [Matrix.mulVec, dotProduct, Fintype.sum_bool, mat, rabbit, v]
    all_goals
      field_simp
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]

/-- Every whole number of periods repeats the same zero count.
Uniform frequency therefore forces a rational share. -/
lemma aperiodic {x : ℕ → Bool} {r : ℝ} (f : HasFreq x false r) (irr : Irrational r) :
    ¬ ∃ k p : ℕ, 0 < p ∧ ∀ n ≥ k, x (n+p) = x n := by
  rintro ⟨k,p,hp,h⟩
  let c := (word x k p).count false
  have reps (m : ℕ) : (word x k (m*p)).count false = m*c := by
    induction m with
    | zero => simp
    | succ m ih =>
      have e : word x (k+p) (m*p) = word x k (m*p) := by
        apply word_eq_iff.mpr
        intro i _
        simp only [Nat.cast_id]
        rw [add_right_comm, h _ (Nat.le_add_right _ _)]
      rw [Nat.succ_mul, Nat.add_comm, word_add, Nat.cast_id, e, List.count_append, ih,
        Nat.add_comm, Nat.add_mul, one_mul]
  have pos : 0 < (p:ℝ) := by exact_mod_cast hp
  have ne : (c:ℝ) - p*r ≠ 0 := by
    intro e
    apply irr
    refine ⟨(c:ℚ)/p, ?_⟩
    push_cast
    exact (div_eq_iff pos.ne').mpr (by linarith)
  have he := abs_pos.mpr ne
  obtain ⟨N,hn⟩ := f (|(c:ℝ) - p*r| / (2*p)) (by positivity)
  have big : N ≤ (N+1)*p := N.le_succ.trans (Nat.le_mul_of_pos_right _ hp)
  have bad := hn _ big k
  rw [reps] at bad
  push_cast at bad
  rw [mul_assoc, ← mul_sub, abs_mul, abs_of_nonneg (show (0:ℝ) ≤ N+1 by positivity)] at bad
  field_simp at bad
  nlinarith [mul_pos (show (0:ℝ) < N+1 by positivity) he]

def alternating (n : ℕ) : Bool := decide (n % 2 = 1)

/-- The second substitution sends every input to the alternating sequence. -/
lemma every_pair (x : ℕ → Bool) : image pair x = alternating := by
  have e (n : ℕ) : act pair (word x 0 n) = word alternating 0 (n*2) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [word_succ, act_append, ih, Nat.succ_mul, word_add]
      have t : word alternating (0 + ((n*2 : ℕ) : ℕ)) 2 = [false,true] := by
        simp [word_succ',alternating]
        all_goals omega
      simp only [Nat.cast_id]
      rw [t]
      rfl
  apply eq_of_words
  intro n
  have g := image_spec (ζ := pair) (by intro a; exact List.cons_ne_nil _ _) x (n+1)
  rw [e, length_word] at g
  exact ⟨_, by omega, g⟩

theorem rabbits :
    Primitive rabbit ∧ (∃! x, image rabbit x = x) ∧
    (∀ n, (pow rabbit n false).length = Nat.fib (n+2)) ∧
    (∀ x, image rabbit x = x →
      HasFreq x false (1 / goldenRatio) ∧ HasFreq x true (1 / goldenRatio^2) ∧
      ¬ ∃ k p : ℕ, 0 < p ∧ ∀ n ≥ k, x (n+p) = x n) ∧
    Primitive pair ∧ (∀ j : ℕ, 1 ≤ j → ∀ x, (image pair)^[j] x = alternating) ∧
    image pair alternating = alternating ∧ Function.Periodic alternating 2 := by
  refine ⟨primitive, fixed, length, ?_, ⟨1,by decide,by decide⟩, ?_, every_pair _, ?_⟩
  · intro x hx
    have freq := frequency nonempty primitive eigen (j := 1) (by decide)
      (x := x) (by simpa using hx)
    exact ⟨freq false, freq true, aperiodic (freq false)
      (by simpa only [v,one_div] using goldenRatio_irrational.inv)⟩
  · rintro (_|j) hj x
    · omega
    · rw [Function.iterate_succ_apply', every_pair]
  · intro n
    simp [alternating]

end Arche.Lessons.Astra.TopSymbols2.Rabbits
