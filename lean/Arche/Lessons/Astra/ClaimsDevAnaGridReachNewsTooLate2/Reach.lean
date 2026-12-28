import Mathlib

/-! The two reach drills. The stencil gives a discrete set of potential input
sites. Its enclosing interval is used for the Courant–Friedrichs–Lewy test. -/

noncomputable section
open Set
namespace Arche.Lessons.Astra.ClaimsDevAnaGridReachNewsTooLate2.Reach

/-- All input sites obtained by following the stencil back through n rows. -/
def sites (h : ℝ) (q : ℕ) : ℕ → ℝ → Set ℝ
  | 0, x => {x}
  | n+1, x => {y | ∃ j : Fin (q+1), y ∈ sites h q n (x - (j.val : ℝ) * h)}

/-- Any update using only those columns. -/
def update {q : ℕ} (h : ℝ) (rule : (Fin (q+1) → ℝ) → ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  rule (fun j => f (x - (j.val : ℝ) * h))

lemma dependence {q : ℕ} (h : ℝ) (rule : (Fin (q+1) → ℝ) → ℝ) (n : ℕ)
    (x : ℝ) (f g : ℝ → ℝ) (agree : EqOn f g (sites h q n x)) :
    (update h rule)^[n] f x = (update h rule)^[n] g x := by
  induction n generalizing x with
  | zero => exact agree (by simp [sites])
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    apply congrArg rule
    funext j
    apply ih
    intro y hy
    exact agree (by rw [sites]; exact ⟨j, hy⟩)

lemma columns (h : ℝ) (q n : ℕ) (x y : ℝ) :
    y ∈ sites h q n x ↔ ∃ j : ℕ, j ≤ n*q ∧ y = x - j*h := by
  induction n generalizing x with
  | zero => simp [sites]
  | succ n ih =>
    rw [sites, Nat.succ_mul]
    constructor
    · rintro ⟨j,hy⟩
      obtain ⟨k,hk,h⟩ := (ih _).mp hy
      exact ⟨k+j.val, by omega, by rw [h]; push_cast; ring⟩
    · rintro ⟨k,hk,h⟩
      refine ⟨⟨k-n*q, by omega⟩, (ih _).mpr ⟨min k (n*q), by omega, ?_⟩⟩
      have e : (k : ℝ) = ↑(k-n*q : ℕ) + ↑(min k (n*q)) := by exact_mod_cast
        (show k = k-n*q + min k (n*q) by omega)
      dsimp only
      rw [h,e]
      ring

/-- The true departure point is inside the closed interval spanned by the stencil. -/
def covered (x h : ℝ) (q : ℕ) (k c : ℝ) : Prop :=
  x - c*k ∈ Icc (x - q*h) x

lemma cfl (x h : ℝ) (q : ℕ) (k c : ℝ) : covered x h q k c ↔ 0 ≤ c*k ∧ c*k ≤ q*h := by
  rw [covered, mem_Icc]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem stretch :
    (10:ℝ) * 0.1 = 1 ∧
    (∀ y : ℝ, y ∈ sites 0.5 2 10 20 ↔ ∃ j : ℕ, j ≤ 20 ∧ y = 20 - j * (0.5:ℝ)) ∧
    IsLeast (sites 0.5 2 10 20) 10 ∧ IsGreatest (sites 0.5 2 10 20) 20 ∧
    (∀ (rule : (Fin 3 → ℝ) → ℝ) (f g : ℝ → ℝ), EqOn f g (sites 0.5 2 10 20) →
      (update 0.5 rule)^[10] f 20 = (update 0.5 rule)^[10] g 20) ∧
    (∀ c : ℝ, covered 20 0.5 2 0.1 c ↔ c ∈ Icc (0:ℝ) 10) ∧
    IsGreatest {c : ℝ | covered 20 0.5 2 0.1 c} 10 := by
  have e (y : ℝ) : y ∈ sites 0.5 2 10 20 ↔ ∃ j : ℕ, j ≤ 20 ∧ y = 20 - j * (0.5:ℝ) :=
    columns 0.5 2 10 20 y
  have eq (c : ℝ) : covered 20 0.5 2 0.1 c ↔ c ∈ Icc (0:ℝ) 10 := by
    rw [cfl,mem_Icc]
    norm_num only [Nat.cast_ofNat]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  refine ⟨by norm_num, e, ⟨(e _).mpr ⟨20, le_rfl, by norm_num⟩, ?_⟩,
    ⟨(e _).mpr ⟨0, by decide, by norm_num⟩, ?_⟩,
    fun rule f g => dependence (q := 2) 0.5 rule 10 20 f g, eq,
    ⟨(eq 10).mpr ⟨by norm_num,le_rfl⟩, fun c hc => ((eq c).mp hc).2⟩⟩
  · intro y hy
    obtain ⟨j,hj,rfl⟩ := (e _).mp hy
    linarith [show (j : ℝ) ≤ 20 by exact_mod_cast hj]
  · intro y hy
    obtain ⟨j,_,rfl⟩ := (e _).mp hy
    linarith [Nat.cast_nonneg (α := ℝ) j]

/-- At one fifth of a second the foot lies strictly between the two samples.
The drill's two choices use interval coverage. Direct sampling gives only one. -/
theorem steps (x : ℝ) :
    (∀ k : ℝ, 0 < k → (covered x 1 1 k 3 ↔ k ≤ 1/3)) ∧
    covered x 1 1 0.2 3 ∧ covered x 1 1 (1/3) 3 ∧
    ¬ covered x 1 1 0.5 3 ∧ ¬ covered x 1 1 1 3 ∧
    x - 3*0.2 ∈ Ioo (x-1) x ∧ x - 3*(1/3) = x-1 ∧
    (∀ k : ℝ, 0 < k → (x - 3*k ∈ sites 1 1 1 x ↔ k = 1/3)) ∧
    x - 3*0.2 ∉ sites 1 1 1 x := by
  have e (k : ℝ) (hk : 0 < k) : covered x 1 1 k 3 ↔ k ≤ 1/3 := by
    rw [cfl]
    norm_num
    constructor
    · rintro ⟨_,h⟩; linarith
    · intro h; constructor <;> linarith
  have q (k : ℝ) (hk : 0 < k) : x - 3*k ∈ sites 1 1 1 x ↔ k = 1/3 := by
    rw [columns]
    constructor
    · rintro ⟨j,hj,he⟩
      norm_num at hj
      interval_cases j <;> norm_num at he <;> linarith
    · rintro rfl
      exact ⟨1,by decide, by norm_num⟩
  refine ⟨e, (e _ (by norm_num)).mpr (by norm_num), (e _ (by norm_num)).mpr le_rfl,
    (e _ (by norm_num)).not.mpr (by norm_num), (e _ (by norm_num)).not.mpr (by norm_num),
    ⟨by linarith, by linarith⟩, by ring, q, (q _ (by norm_num)).not.mpr (by norm_num)⟩

end Arche.Lessons.Astra.ClaimsDevAnaGridReachNewsTooLate2.Reach
