import Arche.Lessons.Undecidable.Rice
import Arche.Lessons.Next.N8Self.BlindSpot

/-! The honest testers cannot be listed, but the dishonest ones can. -/

namespace Arche.Lessons.Next.N8Self.HonestTesters

open Arche.Lessons.Undecidable
open Universal Halting Listable Rice Computable BlindSpot

/-- The set `H` of all `i` for which the tester `φ i` is honest. -/
def H : Set ℕ := {i | Honest (φ i)}

/-- The test of Step 1 for `(i, x, t)`: within `t` steps `φ i x` has stopped with the value `0`
and `φ x x` has stopped. -/
def Lie (i x t : ℕ) : Prop := clock ((i, x), t) = 1 ∧ 0 < clock ((x, x), t)

instance (i x t : ℕ) : Decidable (Lie i x t) := inferInstanceAs (Decidable (_ ∧ _))

/-- The function that is defined nowhere. -/
def nowhere : ℕ →. ℕ := fun _ => Part.none

theorem nowhere_partrec : Partrec nowhere := Partrec.none

/-- Step 1. A lie is found after finitely many steps. -/
theorem not_honest_iff (i : ℕ) : i ∉ H ↔ ∃ x t, Lie i x t := by
  obtain ⟨-, late, -, sound, -⟩ := timed
  constructor
  · intro h
    simp only [H, Honest, Set.mem_ofPred_eq, not_forall, not_not] at h
    obtain ⟨x, h0, hx⟩ := h
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hx
    obtain ⟨k, hk⟩ := late _ _ _ h0
    obtain ⟨l, hl⟩ := late _ _ _ hy
    refine ⟨x, max k l, hk _ (le_max_left _ _), ?_⟩
    rw [hl _ (le_max_right _ _)]
    exact Nat.succ_pos y
  · rintro ⟨x, t, h1, h2⟩ honest
    refine honest x (sound i x t 0 h1) ?_
    obtain ⟨y, hy⟩ := Nat.exists_eq_succ_of_ne_zero h2.ne'
    exact (sound x x t y hy).fst

/-- Step 1. The test is decidable, for all triples at the same time. -/
theorem lie_decidable :
    ComputablePred fun p : ℕ × ℕ => Lie p.1 p.2.unpair.1 p.2.unpair.2 := by
  have cl : Computable clock := timed.1.to_comp
  have cx : Computable fun p : ℕ × ℕ => p.2.unpair.1 := fst.comp (unpair.comp snd)
  have ct : Computable fun p : ℕ × ℕ => p.2.unpair.2 := snd.comp (unpair.comp snd)
  apply Computable.computablePred
  refine (Primrec.and.to_comp.comp
    (Primrec.eq.decide.to_comp.comp (cl.comp ((fst.pair cx).pair ct)) (Computable.const 1))
    (Primrec.nat_lt.decide.to_comp.comp (Computable.const 0)
      (cl.comp ((cx.pair cx).pair ct)))).of_eq fun p => ?_
  exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq]; simp [Lie])

/-- Part (a). -/
theorem complement_listed : Listed (fun i => i ∉ H) := by
  refine listProjection ⟨_, lie_decidable, fun i => (not_honest_iff i).trans ?_⟩
  constructor
  · rintro ⟨x, t, h⟩
    exact ⟨Nat.pair x t, by simpa using h⟩
  · rintro ⟨n, h⟩
    exact ⟨_, _, h⟩

/-- Step 2. Whether `i ∈ H` depends only on the function `φ i`. -/
theorem invariant : Invariant H := by
  intro i j e hi
  change Honest (φ j)
  rw [← e]; exact hi

/-- Step 2. The function that is defined nowhere is honest. -/
theorem nowhere_honest : ∃ i, i ∈ H := by
  obtain ⟨i, hi⟩ := indexOfPart nowhere_partrec
  refine ⟨i, fun x hx => ?_⟩
  rw [hi] at hx
  exact absurd hx (Part.notMem_none _)

/-- Step 2. The constant function `0` is not honest: its own number is a program that stops on
its own number. -/
theorem zero_not_honest : ∃ i, i ∉ H := by
  obtain ⟨i, hi⟩ := indexOfPart (Computable.const 0).partrec
  refine ⟨i, fun h => h i ?_ ?_⟩ <;> rw [hi]
  · exact Part.mem_some 0
  · trivial

/-- Step 2, part (b). -/
theorem not_listed : ¬ Listed (fun i => i ∈ H) := by
  intro l
  have dec : ComputablePred (· ∈ H) := both.mpr ⟨l, complement_listed⟩
  rcases byReduction.1 H dec invariant with e | e
  · obtain ⟨i, hi⟩ := nowhere_honest
    simp [e] at hi
  · obtain ⟨i, hi⟩ := zero_not_honest
    simp [e] at hi

/-- x.logic.self.honest-testers.solution. (a) The complement of `H` is listable. (b) `H` is not.
(c) A machine computes, by one total computable `b`, for each honest tester a true answer that it
does not give; what is not available to a machine is the list of the honest testers, by (b). -/
theorem honest_testers :
    Listed (fun i => i ∉ H) ∧ ¬ Listed (fun i => i ∈ H) ∧
    ∃ b : ℕ → ℕ, Computable b ∧ ∀ i ∈ H, ¬ (φ (b i) (b i)).Dom ∧ 0 ∉ φ i (b i) := by
  obtain ⟨b, cb, hb⟩ := blind_spot
  exact ⟨complement_listed, not_listed, b, cb, fun i hi => (hb _ i rfl hi).1⟩

/-- Against the sentence "the answer is true only if the tester is honest" of Step 3: for the
function `b` of the proof there is a tester that is not honest, and still `b i` never stops on its
own number and the tester does not say so. -/
theorem true_answer_for_a_liar {b : ℕ → ℕ} (hb : ∀ i x, φ (b i) x = g i x) :
    ∃ i ∉ H, ¬ (φ (b i) (b i)).Dom ∧ 0 ∉ φ i (b i) := by
  -- `k` is a number of the constant function `0`; the tester lies about `k` and only there.
  obtain ⟨k, hk⟩ := indexOfPart (Computable.const 0).partrec
  obtain ⟨i, hi⟩ := indexOfPart (improve_partrec nowhere_partrec k)
  have only : ∀ x, 0 ∈ φ i x → x = k := by
    intro x hx
    by_contra ne
    rw [hi, improve_of_ne _ ne] at hx
    exact Part.notMem_none _ hx
  have no : 0 ∉ φ i (b i) := by
    intro h
    have e := only _ h
    have total : (g i (k + 1)).Dom := by
      rw [← hb, e, hk]; trivial
    exact absurd (only _ ((g_dom i (k + 1)).mp total)) (Nat.succ_ne_self k)
  refine ⟨i, fun h => h k ?_ ?_, fun d => no ((dom_iff hb i).mp d), no⟩
  · rw [hi, improve_self]; exact Part.mem_some 0
  · rw [hk]; trivial

end Arche.Lessons.Next.N8Self.HonestTesters
