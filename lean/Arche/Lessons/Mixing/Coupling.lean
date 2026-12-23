import Mathlib
import Arche.Lessons.Mixing.MixingTime
import Arche.Lessons.MarkovChains.Steps

open Matrix Finset
open Arche.Lessons.Positive.Stationary Arche.Lessons.Positive.Convergence
open Arche.Lessons.Mixing.Shared Arche.Lessons.Mixing.Distance Arche.Lessons.Mixing.MixingTime
open Arche.Lessons.MarkovChains.Steps (paths)
noncomputable section
namespace Arche.Lessons.Mixing.Coupling
variable {S : Type} [Fintype S] [DecidableEq S]
variable {P : Matrix S S ℝ} {W : Matrix (S × S) (S × S) ℝ}

/-- A coupling of the chain with itself. -/
structure Coupled (P : Matrix S S ℝ) (W : Matrix (S × S) (S × S) ℝ) : Prop where
  chain : Chain W
  fst : ∀ x y x', ∑ y', W (x, y) (x', y') = P x x'
  snd : ∀ x y y', ∑ x', W (x, y) (x', y') = P y y'

open Classical in
/-- `P_p(X_t ≠ Y_t)`: the weight of the sequences of `t` steps from `p` whose last pair has two
different coordinates. -/
def differ (W : Matrix (S × S) (S × S) ℝ) (t : ℕ) (p : S × S) : ℝ :=
  paths W t p fun l => if ∃ z, l[t]? = some z ∧ z.1 ≠ z.2 then 1 else 0

/-- `P_p(T > t)`: the weight of the sequences of `t` steps from `p` in which the walkers differ
at all the times `0, …, t`. -/
def notMet (W : Matrix (S × S) (S × S) ℝ) (t : ℕ) (p : S × S) : ℝ :=
  paths W t p fun l => if ∀ z ∈ l, z.1 ≠ z.2 then 1 else 0

/-- Step 1: the distribution of `(X_t, Y_t)` is a joint distribution of the two rows. -/
lemma joint_pow (hW : Coupled P W) (t : ℕ) (x y : S) :
    Joint (fun u v => (W ^ t) (x, y) (u, v)) ((P ^ t) x) ((P ^ t) y) := by
  refine ⟨fun u v => (powers hW.chain t).1 _ _, ?_, ?_⟩
  · induction t with
    | zero => intro u; by_cases h : x = u <;> simp [Matrix.one_apply, h]
    | succ t ih =>
      intro x'
      simp only [pow_succ, Matrix.mul_apply]
      rw [sum_comm]
      simp_rw [← mul_sum, Fintype.sum_prod_type, hW.fst, ← sum_mul, ih]
  · induction t with
    | zero => intro u; by_cases h : y = u <;> simp [Matrix.one_apply, h]
    | succ t ih =>
      intro y'
      simp only [pow_succ, Matrix.mul_apply]
      rw [sum_comm]
      simp_rw [← mul_sum, Fintype.sum_prod_type, hW.snd]
      rw [sum_comm]
      simp_rw [← sum_mul, ih]

/-- `P(X_t ≠ Y_t)` computed from the distribution of the pair at time `t`. -/
lemma differ_eq (t : ℕ) (p : S × S) :
    differ W t p = apart fun u v => (W ^ t) p (u, v) := by
  have key : differ W t p = ∑ z : S × S, if z.1 = z.2 then 0 else (W ^ t) p z := by
    unfold differ
    induction t generalizing p with
    | zero =>
      simp only [paths, List.getElem?_cons_zero, Option.some.injEq, exists_eq_left', pow_zero]
      rw [sum_eq_single p]
      · by_cases h : p.1 = p.2 <;> simp [h]
      · intro z _ hz; simp [hz.symm]
      · simp
    | succ t ih =>
      simp only [paths, List.getElem?_cons_succ, ih, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun z _ => ?_
      rw [pow_succ', Matrix.mul_apply]
      split_ifs <;> simp
  rw [key, Fintype.sum_prod_type]
  rfl

/-- Walkers who have met do not differ later, up to sequences of weight zero. -/
lemma differ_diag (stay : ∀ z x' y', x' ≠ y' → W (z, z) (x', y') = 0) (t : ℕ) (z : S) :
    differ W t (z, z) = 0 := by
  unfold differ
  induction t generalizing z with
  | zero => simp [paths]
  | succ t ih =>
    simp only [paths, List.getElem?_cons_succ]
    refine sum_eq_zero fun ⟨u, v⟩ _ => ?_
    by_cases h : u = v
    · subst h; rw [ih, mul_zero]
    · rw [stay z u v h, zero_mul]

/-- If walkers who have met stay together, `X_t ≠ Y_t` has the probability of `T > t`. -/
lemma differ_eq_notMet (stay : ∀ z x' y', x' ≠ y' → W (z, z) (x', y') = 0) (t : ℕ)
    (p : S × S) : differ W t p = notMet W t p := by
  induction t generalizing p with
  | zero => simp [differ, notMet, paths]
  | succ t ih =>
    obtain ⟨x, y⟩ := p
    by_cases h : x = y
    · subst h
      rw [differ_diag stay, notMet, paths]
      simp [MarkovChains.Steps.vanish]
    · unfold differ notMet at ih ⊢
      simp only [paths, List.getElem?_cons_succ, List.forall_mem_cons, ne_eq, h,
        not_false_eq_true, true_and]
      exact sum_congr rfl fun q _ => congrArg _ (ih q)

/-- (a) -/
lemma bound (hP : Chain P) (hW : Coupled P W) (t : ℕ) (x y : S) :
    tv ((P ^ t) x) ((P ^ t) y) ≤ differ W t (x, y) := by
  rw [differ_eq]
  exact tv_le_apart (joint_pow hW t x y) (pow_row_mem hP t x) (pow_row_mem hP t y)

/-- prob.mixing.coupling.proof -/
theorem coupling [Nonempty S] (hP : Chain P) (hW : Coupled P W) :
    (∀ t x y, tv ((P ^ t) x) ((P ^ t) y) ≤ differ W t (x, y)) ∧
    ((∀ z x' y', x' ≠ y' → W (z, z) (x', y') = 0) →
      (∀ t x y, tv ((P ^ t) x) ((P ^ t) y) ≤ notMet W t (x, y)) ∧
      ∀ π ∈ simplex S, π ᵥ* P = π → ∀ t,
        d P π t ≤ univ.sup' univ_nonempty fun p : S × S => notMet W t p) := by
  refine ⟨bound hP hW, fun stay => ?_⟩
  have b (t : ℕ) (x y : S) : tv ((P ^ t) x) ((P ^ t) y) ≤ notMet W t (x, y) :=
    differ_eq_notMet stay t (x, y) ▸ bound hP hW t x y
  refine ⟨b, fun π hπ st t => (d_le_dbar hP hπ st t).trans (dbar_le fun x y => ?_)⟩
  exact (b t x y).trans (le_sup' (fun p : S × S => notMet W t p) (mem_univ (x, y)))

end Arche.Lessons.Mixing.Coupling
