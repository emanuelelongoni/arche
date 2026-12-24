import Arche.Lessons.Complexity.UniversalExp
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# More time, more problems

The time hierarchy theorem and `P ≠ EXP`, for the machines of `TapeMachine.lean`. The universal machine
is built in the files `Universal….lean`; see `Universal.simulation` for step 1.
-/

namespace Arche.Lessons.Complexity.Hierarchy

open Filter Topology TapeMachine Universal UniversalDiagonal UniversalExp

variable {r t : ℕ → ℕ}

/-- A machine that writes `t(n) ≥ n` marks in `O(t(n))` steps shows that `t` is never `0`. -/
lemma clock_pos (lower : ∀ n, n ≤ t n) (clock : Clock t) (n : ℕ) : 1 ≤ t n := by
  by_contra c
  have h0 : t n = 0 := by omega
  obtain ⟨N, k, μ, C, hμ, h⟩ := clock
  obtain ⟨m, hm, stop, -⟩ := h (List.replicate n true)
  rw [List.length_replicate, h0, mul_zero, Nat.le_zero] at hm
  subst hm
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 stop
  obtain ⟨m, -, -, card⟩ := h [true]
  have run : N.run [true] m = N.init := Function.iterate_fixed (Machine.next_of_out hb) m
  have e := (marks_le N k hμ [true] 0).2
  change {z | ((N.init.tape k)).cells z = μ}.ncard ≤ 0 at e
  rw [run] at card
  have := lower 1
  simp only [List.length_singleton] at card
  omega

/-- For long words the simulation ends in time. -/
lemma room (pos : ∀ n, 1 ≤ t n)
    (gap : Tendsto (fun n => (r n : ℝ) ^ 2 / t n) atTop (𝓝 0)) (c i : ℕ) :
    ∃ j, c * r (i + 1 + j) ^ 2 < t (i + 1 + j) := by
  have h := gap.const_mul (c : ℝ)
  rw [mul_zero] at h
  obtain ⟨n, hn, hi⟩ := ((h.eventually (gt_mem_nhds one_pos)).and
    (eventually_ge_atTop (i + 1))).exists
  have p : (0 : ℝ) < t n := by exact_mod_cast pos n
  rw [← mul_div_assoc, div_lt_iff₀ p, one_mul] at hn
  refine ⟨n - (i + 1), ?_⟩
  rw [show i + 1 + (n - (i + 1)) = n by omega]
  exact_mod_cast hn

/-- logic.complexity.hierarchy.proof, step 2: the time hierarchy theorem. The problem is the one
that the diagonal machine decides. -/
theorem hierarchy (lower : ∀ n, n ≤ t n) (clock : Clock t) (hr : ∀ n, n + 1 ≤ r n)
    (gap : Tendsto (fun n => (r n : ℝ) ^ 2 / t n) atTop (𝓝 0)) :
    ∃ L : Set (List Bool), (∃ C', InTime L fun n => C' * t n) ∧ ¬ InTime L r := by
  have pos := clock_pos lower clock
  obtain ⟨N, k, μ, C, hN⟩ := clock
  choose i h a hi hi' stop opposite using diagonal_run hN
  refine ⟨{x | a x = true}, ⟨4 * C + 11, diagonal N, fun x => ⟨a x, (stop x).mono ?_, Iff.rfl⟩⟩, ?_⟩
  · have h₁ := lower x.length
    have h₂ := pos x.length
    have h₃ := hi' x
    calc 4 * x.length + 4 * i x + 7
        ≤ 4 * t x.length + 4 * (C * t x.length) + 7 * t x.length := by omega
      _ = (4 * C + 11) * t x.length := by ring
  · rintro ⟨M, hM⟩
    obtain ⟨d, c, sim⟩ := simulation M
    obtain ⟨j, hj⟩ := room pos gap c d.length
    let x := d ++ false :: List.replicate j true
    have hx : x.length = d.length + 1 + j := by simp [x]; omega
    obtain ⟨b, hb, ans⟩ := hM x
    have s := (sim (false :: List.replicate j true) x x (h x) (r x.length) b
      (by have := hr x.length; omega) hb).mono
      (show c * r x.length ^ 2 ≤ i x by have := hi x; rw [hx] at this ⊢; omega)
    have flip := opposite x b s
    have : b = true ↔ a x = true := ans
    rw [flip] at this
    cases b <;> simp at this

/-- The clocks of step 3 have a vanishing ratio. -/
lemma clocks : Tendsto (fun n : ℕ =>
    (((2 ^ n + n + 1 : ℕ) : ℝ) ^ 2 / ((8 ^ (n + 1) : ℕ) : ℝ))) atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n => by positivity) (fun n => ?_)
  push_cast
  have le : (n : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n))
  rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (2 * 2 ^ n : ℝ) ^ 2 * 2 ^ n := by gcongr; linarith
    _ = 4 * (8 : ℝ) ^ n := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul, mul_comm 3 n, pow_mul]; ring
    _ ≤ _ := by rw [pow_succ]; linarith [show (0 : ℝ) ≤ 8 ^ n by positivity]

/-- Every fixed polynomial is at most `2^n + n + 1` for all large `n`. -/
lemma dominates (C k : ℕ) : ∀ᶠ n : ℕ in atTop, C * (n + 1) ^ k ≤ 2 ^ n + n + 1 := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt k (show (1 : ℝ) < 2 by norm_num)).const_mul
    (2 * (C : ℝ))
  rw [mul_zero] at h
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds one_pos))
  filter_upwards [eventually_ge_atTop N] with n hn
  have e := hN (n + 1) (by omega)
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul, pow_succ] at e
  have u : (C : ℝ) * ((n + 1 : ℕ) : ℝ) ^ k < 2 ^ n := by linarith
  have w : C * (n + 1) ^ k < 2 ^ n := by exact_mod_cast u
  omega

/-- Every problem in `P` can be decided in time `2^n + n + 1`: the answers for the short inputs are
stored in the states. -/
lemma P_fast {L : Set (List Bool)} (h : L ∈ P) : InTime L fun n => 2 ^ n + n + 1 := by
  obtain ⟨C, k, M, hM⟩ := h
  obtain ⟨N, hN⟩ := eventually_atTop.1 (dominates (2 * C + 4) (k + 1))
  obtain ⟨M', h'⟩ := stored N hM
  refine ⟨M', h'.mono fun n => ?_⟩
  split_ifs with hn
  · have := Nat.lt_two_pow_self (n := n)
    change 2 * n + 2 ≤ 2 ^ n + n + 1
    omega
  · refine le_trans ?_ (hN n (by omega))
    have e₁ : (n + 1) ^ k ≤ (n + 1) ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have e₂ : n + 1 ≤ (n + 1) ^ (k + 1) := Nat.le_self_pow (by omega) _
    have e₃ := Nat.mul_le_mul_left (2 * C) e₁
    rw [add_mul, ← mul_assoc]
    omega

/-- logic.complexity.hierarchy.proof, step 3. -/
theorem P_ne_EXP : P ≠ EXP := fun e => by
  obtain ⟨L, ⟨C, hC⟩, slow⟩ := hierarchy (t := fun n => 8 ^ (n + 1)) (r := fun n => 2 ^ n + n + 1)
    (fun n => by have := Nat.lt_pow_self (n := n + 1) (show 1 < 8 by norm_num); omega)
    clock_eight (fun n => Nat.succ_le_succ (Nat.le_add_left n (2 ^ n))) clocks
  have : L ∈ EXP := by
    obtain ⟨M, hM⟩ := hC
    refine ⟨C + 3, 1, M, hM.mono fun n => ?_⟩
    calc C * 8 ^ (n + 1) ≤ 2 ^ (C * (n + 1)) * 2 ^ (3 * (n + 1)) := by
          rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul]
          gcongr
          exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num)
            (Nat.le_mul_of_pos_right _ (by omega)))
      _ = 2 ^ ((C + 3) * (n + 1) ^ 1) := by rw [← pow_add]; congr 1; ring
  rw [← e] at this
  exact slow (P_fast this)

/-- logic.complexity.hierarchy.proof: the whole statement. -/
theorem certificate :
    (∀ t r : ℕ → ℕ, (∀ n, n ≤ t n) → Clock t → (∀ n, n + 1 ≤ r n) →
      Tendsto (fun n => (r n : ℝ) ^ 2 / t n) atTop (𝓝 0) →
      ∃ L : Set (List Bool), (∃ C', InTime L fun n => C' * t n) ∧ ¬ InTime L r) ∧ P ≠ EXP :=
  ⟨fun _ _ lower clock hr gap => hierarchy lower clock hr gap, P_ne_EXP⟩

end Arche.Lessons.Complexity.Hierarchy
