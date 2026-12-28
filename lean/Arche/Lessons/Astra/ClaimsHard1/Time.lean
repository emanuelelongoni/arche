import Arche.Lessons.Complexity.Hierarchy
import Arche.Lessons.Complexity.MachineHidden

namespace Arche.Lessons.Astra.ClaimsHard1.Time
open Arche.Lessons.Complexity TapeMachine UniversalCore UniversalDiagonal UniversalExp Universal

variable {x : List Bool}

/- Adapted from UniversalExp.clock_eight. A single doubling per symbol
gives enough time for any fixed polynomial with quadratic simulation overhead. -/
/-- One mark, then twice as many; and again for each symbol of the input. -/
def binaryClock : PrC := .seq (.act fun _ _ r => wr 0 (some true) (r true) 0 0)
  (.seq double (.loop (fun _ i _ => i != none)
    (.seq double (.act fun _ _ r => wr 1 (r false) (r true) 0 0))))

lemma costBound (n : ℕ) :
    ∑ i ∈ Finset.range n, (7 * 2 ^ (i + 1) + 4 + 1 + 1) ≤ 99 * 2 ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ 2 (n + 1)]
    have : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow _ _ (by norm_num)
    omega

lemma binaryClock_spec : Triple x (· = two 0 (pile 0) (pile 0)) binaryClock (200 * 2 ^ (x.length + 1))
    (· = two x.length (cnt (2 ^ (x.length + 1))) (pile 0)) := by
  have st : ∀ T : Tape (Option Bool), T.act T.read 0 = T := act_stay
  have A₁ : Triple x (· = two 0 (pile 0) (pile 0))
      (.act fun _ _ r => wr 0 (some true) (r true) 0 0) 1 (· = two 0 (cnt 1) (pile 0)) :=
    Triple.act fun s e => by
      subst e
      rw [Store.fire, two_wr, read_true, st]
      congr 1
      ext1
      · simpa [cnt, pile, Tape.act] using marks_push 0
      · simp [cnt, pile, Tape.act]
  have A₂ := Triple.loop (x := x) (c := fun _ i _ => i != none)
    (p := .seq double (.act fun _ _ r => wr 1 (r false) (r true) 0 0))
    (fun i => (· = two (i : ℤ) (cnt (2 ^ (i + 1))) (pile 0))) x.length
    (fun i => 7 * 2 ^ (i + 1) + 4 + 1)
    (fun i hi s e => by
      subst e
      simp only [Store.check, two, bne_iff_ne]
      exact Option.isSome_iff_ne_none.1 (inputCell_isSome.2 (by omega)))
    (fun s e => by subst e; simp [Store.check, two, inputCell_nat])
    (fun i hi => (double_spec (2 ^ (i + 1))).seq (Triple.act fun s e => by
      subst e
      rw [Store.fire, two_wr, read_false, read_true, st, st]
      congr 2; ring))
  refine (A₁.seq ((double_spec 1).seq (A₂.weaken (by simp) le_rfl fun _ h => h))).weaken
    (fun _ h => h) ?_ fun _ h => h
  have := costBound x.length
  have : 2 ≤ 2 ^ (x.length + 1) := Nat.le_self_pow (by omega) 2
  omega

/-- `2^(n+1)` marks can be written in `O(2^(n+1))` steps. -/
theorem clockBinary : Clock fun n => 2 ^ (n + 1) := by
  refine ⟨binaryClock.compile none () fun _ => true, false, some true, 200, by simp [Prog.compile],
    fun x => ?_⟩
  obtain ⟨n, t, hn, ev, e⟩ := binaryClock_spec (x := x) _ rfl
  subst e
  have run := compile_run ev none () fun _ => true
  have hi : (two 0 (pile 0) (pile 0)).at (some binaryClock.entry) =
      (binaryClock.compile none () fun _ => true).init := by
    have m0 : pile 0 = ⟨fun _ => none, 0⟩ := by
      ext z
      · simp only [pile, marks]; rw [ite_eq_right (by omega)]
      · rfl
    rw [m0]; unfold two Store.at Machine.init; congr 1; funext k; cases k <;> rfl
  rw [hi] at run
  refine ⟨n, hn, ?_, ?_⟩
  · unfold Machine.run; rw [run]; rfl
  · unfold Machine.run; rw [run]; exact ncard_marks _

theorem certificate :
    ∃ L : Set (List Bool), (∃ C : ℕ, InTime L fun n => C * 3^n) ∧ L ∉ TapeMachine.P := by
  obtain ⟨N, k, μ, C, hN⟩ := clockBinary
  choose i h a hi hi' stop opposite using diagonal_run hN
  refine ⟨{x | a x = true}, ⟨8*C+11, diagonal N, fun x => ⟨a x,(stop x).mono ?_,Iff.rfl⟩⟩, ?_⟩
  · have lower := Nat.lt_two_pow_self (n := x.length)
    have le : 2^x.length ≤ 3^x.length := Nat.pow_le_pow_left (by decide) _
    have bound := hi' x
    simp only [pow_succ] at bound
    have := Nat.mul_le_mul_left C le
    rw [add_mul, mul_assoc]
    nlinarith
  · rintro ⟨B, p, M, hM⟩
    obtain ⟨d, c, sim⟩ := simulation M
    obtain ⟨n, hn, gap⟩ := Arche.Lessons.Complexity.Machine.poly_lt
      (c*(B+1)^2) (p*2) d.length
    let w := d ++ false :: List.replicate (n-d.length-1) true
    have hw : w.length = n := by simp [w]; omega
    obtain ⟨b,hb,ans⟩ := hM w
    rw [hw] at hb
    have ev := sim (false :: List.replicate (n-d.length-1) true) w w (h w)
      ((B+1)*(n+1)^p) b (by exact Nat.one_le_iff_ne_zero.mpr (by positivity))
      (hb.mono (Nat.mul_le_mul_right _ (by omega)))
    have bound : c * ((B+1)*(n+1)^p)^2 ≤ i w := by
      apply le_trans _ (hi w)
      rw [hw, mul_pow, ← pow_mul, ← mul_assoc]
      exact gap.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
    have flip := opposite w b (ev.mono bound)
    change b = true ↔ a w = true at ans
    rw [flip] at ans
    cases b <;> simp at ans

end Arche.Lessons.Astra.ClaimsHard1.Time
