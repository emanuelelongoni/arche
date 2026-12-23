import Mathlib

namespace Arche.Lessons.Complexity.Sorting

open Finset Real
abbrev OrderingOf (n : ℕ) := Equiv.Perm (Fin n)

inductive Tree (n : ℕ) where
| done (answer : OrderingOf n)
| ask (i j : Fin n) (yes no : Tree n)

variable {n : ℕ}
def run (p : OrderingOf n) : Tree n → OrderingOf n × ℕ
| .done a => (a, 0)
| .ask i j y z =>
  let r := if p i < p j then run p y else run p z
  (r.1, r.2 + 1)

lemma adversary (t : Tree n) (S : Finset (OrderingOf n)) (hs : S.Nonempty)
    (ok : ∀ p ∈ S, (run p t).1 = p) :
    ∃ p ∈ S, S.card ≤ 2 ^ (run p t).2 := by
  induction t generalizing S with
  | done a =>
    obtain ⟨p,hp⟩ := hs
    refine ⟨p,hp,?_⟩
    change S.card ≤ 2 ^ (0 : ℕ)
    rw [pow_zero]
    exact card_le_one.mpr fun x hx y hy => (ok x hx).symm.trans (ok y hy)
  | ask i j y z iy iz =>
    let A := S.filter fun p => p i < p j
    let B := S.filter fun p => ¬ p i < p j
    have split : A.card + B.card = S.card := card_filter_add_card_filter_not ..
    have pos := card_pos.mpr hs
    by_cases h : B.card ≤ A.card
    · obtain ⟨p,hp,b⟩ := iy A (card_pos.mp (by omega)) (by
        intro q hq
        obtain ⟨m,l⟩ := mem_filter.mp hq
        simpa [run,l] using ok q m)
      obtain ⟨m,l⟩ := mem_filter.mp hp
      refine ⟨p,m,?_⟩
      simp only [run, ite_eq_left l, pow_succ]
      omega
    · obtain ⟨p,hp,b⟩ := iz B (card_pos.mp (by omega)) (by
        intro q hq
        obtain ⟨m,l⟩ := mem_filter.mp hq
        simpa [run,l] using ok q m)
      obtain ⟨m,l⟩ := mem_filter.mp hp
      refine ⟨p,m,?_⟩
      simp only [run, ite_eq_right l, pow_succ]
      omega

/-- logic.complexity.sorting.proof. A consistent order forces both bounds. -/
theorem sorting (hn : 1 ≤ n) (t : Tree n) (ok : ∀ p, (run p t).1 = p) :
    ∃ p, ⌈log (n.factorial : ℝ) / log 2⌉ ≤ ((run p t).2 : ℤ) ∧
      (n : ℝ) * (log n / log 2) - n * (log (exp 1) / log 2) ≤
        (⌈log (n.factorial : ℝ) / log 2⌉ : ℤ) := by
  obtain ⟨p,_,b⟩ := adversary t univ univ_nonempty (fun q _ => ok q)
  simp [OrderingOf, Fintype.card_perm] at b
  have fp : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have lp : 0 < log 2 := log_pos (by norm_num)
  refine ⟨p, Int.ceil_le.mpr ?_, le_trans ?_ (Int.le_ceil _)⟩
  · have l := log_le_log fp (show (n.factorial : ℝ) ≤ 2 ^ (run p t).2 by exact_mod_cast b)
    rw [log_pow] at l
    push_cast
    exact (div_le_iff₀ lp).mpr l
  · have np : 0 < (n : ℝ) := by exact_mod_cast hn
    have e := pow_div_factorial_le_exp n np.le n
    have l := log_le_log (div_pos (pow_pos np n) fp) e
    rw [log_div (by positivity) fp.ne', log_pow, log_exp] at l
    rw [log_exp]
    field_simp
    linarith

end Arche.Lessons.Complexity.Sorting
