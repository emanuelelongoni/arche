import Mathlib

open Finset
noncomputable section
namespace Arche.Lessons.MarkovChains.Steps

variable {S : Type} [Fintype S] [DecidableEq S]

variable (P : Matrix S S ℝ)

/-- Sum over paths of n transitions, recording the initial and final states. -/
def paths : ℕ → S → (List S → ℝ) → ℝ
  | 0, x, F => F [x]
  | n+1, x, F => ∑ y, P x y * paths n y (fun l => F (x :: l))

/-- prob.chains.steps.proof (a). -/
theorem endpoint (n : ℕ) (x y : S) :
    paths P n x (fun l => if l[n]? = some y then 1 else 0) = (P ^ n) x y := by
  induction n generalizing x with
  | zero => simp [paths, Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply, paths]
    simp only [List.getElem?_cons_succ, ih]

omit [DecidableEq S] in
lemma scale (k : ℕ) (x : S) (B : List S → ℝ) (c : ℝ) :
    paths P k x (fun l => c * B l) = c * paths P k x B := by
  induction k generalizing x B with
  | zero => rfl
  | succ k ih =>
    rw [paths, paths, mul_sum]
    exact sum_congr rfl fun z _ => by rw [ih z (fun l => B (x :: l)), mul_left_comm]

omit [DecidableEq S] in
lemma vanish (k : ℕ) (x : S) : paths P k x (fun _ => 0) = 0 := by
  simpa using scale P k x (fun _ => 1) 0

lemma cut (m k : ℕ) (x : S) (A B : List S → ℝ) (y : S) :
    paths P (m+k) x (fun l =>
      if l[m]? = some y then A (l.take (m+1)) * B (l.drop m) else 0) =
    paths P m x (fun l => if l[m]? = some y then A l else 0) * paths P k y B := by
  induction m generalizing A x with
  | zero =>
    simp only [zero_add, paths, List.getElem?_cons_zero, Option.some.injEq]
    cases k with
    | zero => by_cases h : x = y <;> simp [paths, h]
    | succ k =>
      by_cases h : x = y
      · subst x
        simp [paths, Finset.mul_sum, scale, mul_left_comm]
      · simp [paths, h, vanish]
  | succ m ih =>
    rw [Nat.succ_add, paths, paths, Finset.sum_mul]
    apply sum_congr rfl
    intro z _
    rw [mul_assoc]
    exact congrArg (P x z * ·) (ih z (fun l => A (x :: l)))

/-- prob.chains.steps.proof (b). The two indicators inspect overlapping segments. -/
theorem splitEvent (m k : ℕ) (x y : S) (A B : Set (List S)) :
    paths P (m+k) x (fun l => if l[m]? = some y then
      A.indicator 1 (l.take (m+1)) * B.indicator 1 (l.drop m) else 0) =
    paths P m x (fun l => if l[m]? = some y then A.indicator 1 l else 0) *
      paths P k y (B.indicator 1) :=
  cut P m k x _ _ y


/-- prob.chains.steps.proof. Endpoint law and factorization at the cut. -/
theorem steps (m k : ℕ) (x y : S) (A B : Set (List S)) :
    paths P k x (fun l => if l[k]? = some y then 1 else 0) = (P ^ k) x y ∧
    paths P (m+k) x (fun l => if l[m]? = some y then
      A.indicator 1 (l.take (m+1)) * B.indicator 1 (l.drop m) else 0) =
    paths P m x (fun l => if l[m]? = some y then A.indicator 1 l else 0) *
      paths P k y (B.indicator 1) :=
  ⟨endpoint P k x y, splitEvent P m k x y A B⟩

/-- The positive-edge reachability convention used in the other certificates. -/
lemma reach_iff (hp : ∀ x y, 0 ≤ P x y) (x y : S) :
    Relation.ReflTransGen (fun u v => 0 < P u v) x y ↔
      ∃ n : ℕ, 0 < paths P n x (fun l => if l[n]? = some y then 1 else 0) := by
  simp_rw [endpoint]
  have nn (n : ℕ) (u v : S) : 0 ≤ (P ^ n) u v := by
    induction n generalizing u with
    | zero => simp [Matrix.one_apply]; split <;> simp
    | succ n ih =>
      rw [pow_succ',Matrix.mul_apply]
      exact sum_nonneg fun z _ => mul_nonneg (hp u z) (ih z)
  constructor
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0,by simp⟩
    | @head u v edge _ ih =>
      obtain ⟨n,hn⟩ := ih
      refine ⟨n+1,?_⟩
      rw [pow_succ',Matrix.mul_apply]
      exact sum_pos' (fun z _ => mul_nonneg (hp u z) (nn n z y))
        ⟨v,mem_univ _,mul_pos edge hn⟩
  · rintro ⟨n,hn⟩
    induction n generalizing x with
    | zero =>
      by_cases h : x = y
      · subst x; exact .refl
      simp [h] at hn
    | succ n ih =>
      rw [pow_succ',Matrix.mul_apply] at hn
      obtain ⟨z,hz⟩ : ∃ z, 0 < P x z * (P ^ n) z y := by
        by_contra! h
        exact hn.not_ge (sum_nonpos fun z _ => h z)
      exact (ih z (pos_of_mul_pos_right hz (hp x z))).head
        (pos_of_mul_pos_left hz (nn n z y))

end Arche.Lessons.MarkovChains.Steps
