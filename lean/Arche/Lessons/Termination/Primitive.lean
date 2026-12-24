import Arche.Lessons.Termination.Hierarchy
import Arche.Lessons.Undecidable.Ackermann

/-! Primitive recursive functions of any finite arity are the class `PR` of the certificate of
`logic.diagonal.ackermann`, whose part (a) is used here as in the text. -/

namespace Arche.Lessons.Termination.Primitive

open ONote Undecidable.Ackermann

/-- The finite levels `f_k`. -/
abbrev F (k : ℕ) : ℕ → ℕ := fastGrowing (ofNat k)

lemma F_zero (n : ℕ) : F 0 n = n + 1 := by simp [F]

lemma F_succ (k n : ℕ) : F (k + 1) n = (F k)^[n] n := by
  rw [F, Hierarchy.ofNat_succ', fastGrowing_succ _ (Hierarchy.fs_add_one _ inferInstance)]

lemma F_mono (k : ℕ) : Monotone (F k) :=
  monotone_nat_of_le_succ fun n => ((Hierarchy.hierarchy.1 (ofNat k) inferInstance).1 n).le

lemma F_le (k n : ℕ) : n ≤ F k n := (Hierarchy.hierarchy.1 (ofNat k) inferInstance).2.1 n

lemma F_lt (k : ℕ) {n : ℕ} (h : 1 ≤ n) : n < F k n :=
  (Hierarchy.hierarchy.1 (ofNat k) inferInstance).2.2 n h

/-! ### Step 1: the finite levels are primitive recursive -/

lemma levels_pr (k : ℕ) : PR (k := 1) (fun x => F k (x 0)) := by
  induction k with
  | zero => simpa only [F_zero] using PR.succ
  | succ k ih =>
    -- `(i,n) ↦ f_k^i(n)` by primitive recursion on `i`
    have base : PR (k := 1) (fun x => x 0) := PR.proj 0
    have step : PR (k := 3) (fun y => F k (y 0)) :=
      PR.comp (u := fun _ => fun y : Args 3 => y 0) ih fun _ => PR.proj 0
    have value (x : Args 1) (i : ℕ) :
        loop (fun x : Args 1 => x 0) (fun y : Args 3 => F k (y 0)) x i = (F k)^[i] (x 0) := by
      induction i with
      | zero => rfl
      | succ i hi => rw [Function.iterate_succ_apply', ← hi]; rfl
    have both : PR (k := 2) (fun y => (F k)^[y 0] (y 1)) := by
      have := PR.recn base step
      simp only [value] at this
      exact this
    simp only [F_succ]
    exact PR.comp (u := fun _ => fun x : Args 1 => x 0) both fun _ => PR.proj 0

/-! ### Step 2: Ackermann's rows -/

/-- `A(m+1,n)` arises from 1 by applying `A(m,·)` exactly `n+1` times. -/
lemma ack_iterate (m n : ℕ) : ack (m + 1) n = (ack m)^[n + 1] 1 := by
  induction n with
  | zero => rw [ack_succ_zero]; rfl
  | succ n ih => rw [ack_succ_succ, ih, ← Function.iterate_succ_apply' (ack m)]

lemma rows (m n : ℕ) : ack m n + 2 ≤ F m (n + 2) := by
  induction m generalizing n with
  | zero => rw [ack_zero, F_zero]
  | succ m ih =>
    let B (y : ℕ) := ack m (y - 2) + 2
    have hB (y : ℕ) (hy : 2 ≤ y) : B y ≤ F m y := by
      have := ih (y - 2)
      rwa [Nat.sub_add_cancel hy] at this
    have conj (i : ℕ) : (ack m)^[i] 1 + 2 = B^[i] 3 := by
      induction i with
      | zero => rfl
      | succ i hi =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← hi]
        simp only [B, Nat.add_sub_cancel]
    have compare (i : ℕ) : B^[i] 3 ≤ (F m)^[i] 3 := by
      induction i with
      | zero => exact le_rfl
      | succ i hi =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        refine (hB _ ?_).trans (F_mono m hi)
        rw [← conj]; omega
    have three : 3 ≤ F m (n + 2) :=
      le_trans (F_lt m (n := 2) (by omega)) (F_mono m (by omega))
    calc ack (m + 1) n + 2 = B^[n + 1] 3 := by rw [ack_iterate, conj]
      _ ≤ (F m)^[n + 1] 3 := compare _
      _ ≤ (F m)^[n + 1] (F m (n + 2)) := (F_mono m).iterate _ three
      _ = F (m + 1) (n + 2) := by rw [F_succ, ← Function.iterate_succ_apply]

/-! ### Step 3: the bound -/

lemma level_succ (j : ℕ) {M : ℕ} (h : 1 ≤ M) : F j M ≤ F (j + 1) M := by
  rw [F_succ]; exact Hierarchy.le_iterate _ inferInstance h

lemma level_mono {j k : ℕ} (hjk : j ≤ k) {M : ℕ} (h : 1 ≤ M) : F j M ≤ F k M := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact ih.trans (level_succ k h)

lemma F_one (n : ℕ) : F 1 n = 2 * n := congrFun fastGrowing_one n

lemma bound {r : ℕ} (g : Args r → ℕ) (hg : PR g) :
    ∃ k, ∀ x, 2 ≤ Finset.univ.sup x → g x < F k (Finset.univ.sup x) := by
  obtain ⟨m₀, h₀⟩ := certificate.1 r g hg
  let m := max m₀ 1
  refine ⟨m + 1, fun x hM => ?_⟩
  set M := Finset.univ.sup x
  have h1 : g x < ack m M := (h₀ x).trans_le (level M (le_max_left _ _))
  have h2 : M + 2 ≤ F m M := by
    have := level_mono (le_max_right m₀ 1) (M := M) (by omega)
    rw [F_one] at this
    exact le_trans (by omega) this
  calc g x < ack m M := h1
    _ < F m (M + 2) := by have := rows m M; omega
    _ ≤ F m (F m M) := F_mono m h2
    _ = (F m)^[2] M := rfl
    _ ≤ (F m)^[M] M := Function.monotone_iterate_of_id_le (F_le m) hM M
    _ = F (m + 1) M := (F_succ m M).symm

/-! ### Step 4: the first limit -/

lemma omega_dominates (g : ℕ → ℕ) (hg : PR (k := 1) fun x => g (x 0)) :
    Hierarchy.Dominates (fastGrowing omega) g := by
  obtain ⟨k, hk⟩ := bound _ hg
  refine ⟨max k 2, fun n hn => ?_⟩
  have h2 : 2 ≤ n := le_of_max_le_right hn
  have := hk (fun _ => n) (by simpa using h2)
  rw [Hierarchy.fast_omega]
  exact (by simpa using this : g n < F k n).trans_le
    (level_mono (by have := le_of_max_le_left hn; omega) (by omega))

/-- logic.termination.primitive.proof. All three parts; the maximum of the arguments is
`Finset.univ.sup x`. -/
theorem primitive :
    (∀ k, PR (k := 1) fun x => fastGrowing (ofNat k) (x 0)) ∧
    (∀ r ≥ 1, ∀ g : Args r → ℕ, PR g → ∃ k, ∀ x, 2 ≤ Finset.univ.sup x →
      g x < fastGrowing (ofNat k) (Finset.univ.sup x)) ∧
    (∀ g : ℕ → ℕ, PR (k := 1) (fun x => g (x 0)) →
      ∃ N, ∀ n ≥ N, g n < fastGrowing omega n) ∧
    ¬ PR (k := 1) (fun x => fastGrowing omega (x 0)) := by
  refine ⟨levels_pr, fun r _ g hg => bound g hg, omega_dominates, fun h => ?_⟩
  obtain ⟨N, hN⟩ := omega_dominates _ h
  exact lt_irrefl _ (hN N le_rfl)

end Arche.Lessons.Termination.Primitive
