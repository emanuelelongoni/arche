import Mathlib
import Arche.Lessons.FiniteChance.Entropy
import Arche.Lessons.CodesAndInformation.Divergence

noncomputable section
namespace Arche.Lessons.Entropy.SecondLaw
open FiniteChance.Space FiniteChance.Entropy CodesAndInformation.Divergence Finset Real
open scoped Classical
variable {S : Type} [Fintype S]

/-- The matrix of a Markov chain on `S`. -/
structure Chain (S : Type) [Fintype S] where
  P : Matrix S S ℝ
  nonneg : ∀ x y, 0 ≤ P x y
  row : ∀ x, ∑ y, P x y = 1

/-- One step of the chain: `(pP)(y) = ∑ x, p(x) P(x,y)`. -/
def step (M : Chain S) (p : Law S) : Law S where
  w y := ∑ x, p.w x * M.P x y
  pos y := sum_nonneg fun x _ => mul_nonneg (p.pos x) (M.nonneg x y)
  total := by
    rw [sum_comm]
    simp only [← mul_sum, M.row, mul_one, p.total]

/-- The distribution `pP^t`, with the power of the matrix. -/
lemma power (M : Chain S) (p : Law S) (t : ℕ) :
    ((step M)^[t] p).w = Matrix.vecMul p.w (M.P ^ t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', pow_succ, ← Matrix.vecMul_vecMul, ← ih]
    rfl

/-- The inequality for one place `y`, by the inequality for sums of quotients. -/
lemma place (M : Chain S) (p q : Law S) (h : ∀ x, 0 < p.w x → 0 < q.w x) (y : S) :
    (step M p).w y * log ((step M p).w y / (step M q).w y) ≤
      ∑ x, p.w x * M.P x y * log (p.w x / q.w x) := by
  let s := univ.filter fun x => 0 < q.w x * M.P x y
  have out (x) (hx : x ∉ s) : q.w x * M.P x y = 0 ∧ p.w x * M.P x y = 0 := by
    have z : q.w x * M.P x y = 0 := le_antisymm (by simpa [s] using hx)
      (mul_nonneg (q.pos x) (M.nonneg x y))
    refine ⟨z, (mul_eq_zero.mp z).elim (fun a => ?_) (fun a => by rw [a, mul_zero])⟩
    rcases (p.pos x).eq_or_lt with b|b
    · rw [← b, zero_mul]
    · exact absurd a (h x b).ne'
  have sp : ∑ x ∈ s, p.w x * M.P x y = (step M p).w y :=
    sum_subset (subset_univ _) fun x _ hx => (out x hx).2
  have sq : ∑ x ∈ s, q.w x * M.P x y = (step M q).w y :=
    sum_subset (subset_univ _) fun x _ hx => (out x hx).1
  have right : D s (fun x => p.w x * M.P x y) (fun x => q.w x * M.P x y) =
      ∑ x, p.w x * M.P x y * log (p.w x / q.w x) := by
    rw [← sum_subset (subset_univ s) fun x _ hx => by rw [(out x hx).2, zero_mul]]
    refine sum_congr rfl fun x hx => ?_
    have a : M.P x y ≠ 0 := fun e => by simp [s, e] at hx
    rw [mul_div_mul_right _ _ a]
  rcases ((step M p).pos y).eq_or_lt with z|z
  · rw [← z, zero_mul, ← right]
    refine (sum_eq_zero fun x hx => ?_).ge
    have := (sum_eq_zero_iff_of_nonneg fun x _ =>
      mul_nonneg (p.pos x) (M.nonneg x y)).mp z.symm x (mem_univ x)
    simp [this]
  · have l := logSum s (fun x => p.w x * M.P x y) (fun x => q.w x * M.P x y)
      (fun x _ => mul_nonneg (p.pos x) (M.nonneg x y))
      (fun x hx => (mem_filter.mp hx).2) (sp ▸ z)
    rwa [sp, sq, right] at l

/-- prob.entropy.second-law.proof, step 1. -/
theorem oneStep (M : Chain S) (p q : Law S) (h : ∀ x, 0 < p.w x → 0 < q.w x) :
    D univ (step M p).w (step M q).w ≤ D univ p.w q.w := by
  refine (sum_le_sum fun y _ => place M p q h y).trans_eq ?_
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_mul, ← mul_sum, M.row, mul_one]

/-- For the uniform distribution the relative entropy is `ln n` minus the entropy. -/
lemma fromUniform [Nonempty S] (p : Law S) :
    D univ p.w (uniform S).w = log (Fintype.card S) - log 2 * H p id := by
  have m (x) : mass p id x = p.w x := by simp [mass]
  rw [← const p (log (Fintype.card S)), H, E, E, D, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  simp only [id, m, info, uniform]
  by_cases z : p.w x = 0
  · simp [z]
  rw [div_inv_eq_mul, log_mul z (by simp)]
  field_simp [two.ne']
  ring

/-- prob.entropy.second-law.proof: (a), (b) and the statement on the entropy. The matrix power
is the one of Mathlib, and the entropy is that of a variable with the distribution `pP^t`. -/
theorem certify (M : Chain S) :
    (∀ p q : Law S, (∀ x, 0 < p.w x → 0 < q.w x) →
      D univ (Matrix.vecMul p.w M.P) (Matrix.vecMul q.w M.P) ≤ D univ p.w q.w) ∧
    (∀ p q : Law S, Matrix.vecMul q.w M.P = q.w → (∀ x, 0 < q.w x) →
      Antitone fun t : ℕ => D univ (Matrix.vecMul p.w (M.P ^ t)) q.w) ∧
    ∀ [Nonempty S], Matrix.vecMul (uniform S).w M.P = (uniform S).w →
      ∀ p : Law S, (∀ t, ((step M)^[t] p).w = Matrix.vecMul p.w (M.P ^ t)) ∧
        Monotone fun t : ℕ => H ((step M)^[t] p) id := by
  have b (p q : Law S) (st : Matrix.vecMul q.w M.P = q.w) (pos : ∀ x, 0 < q.w x) :
      Antitone fun t : ℕ => D univ ((step M)^[t] p).w q.w := by
    refine antitone_nat_of_succ_le fun t => ?_
    have o := oneStep M ((step M)^[t] p) q fun x _ => pos x
    rw [Function.iterate_succ_apply']
    rwa [show (step M q).w = q.w from st] at o
  refine ⟨oneStep M, fun p q st pos => ?_, fun st p => ⟨power M p, fun t u tu => ?_⟩⟩
  · simpa only [power] using b p q st pos
  · have := b p (uniform S) st (fun _ => by simp [uniform, Fintype.card_pos]) tu
    simp only [fromUniform] at this
    exact le_of_mul_le_mul_left (by linarith) two

end Arche.Lessons.Entropy.SecondLaw
