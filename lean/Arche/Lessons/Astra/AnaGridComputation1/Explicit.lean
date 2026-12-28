import Arche.Lessons.Astra.AnaGridComputation1.Shared
namespace Arche.Lessons.Astra.AnaGridComputation1.Explicit
open Shared Real Set
noncomputable section

def S (h s : ℝ) (v : ℝ → ℝ) (x : ℝ) :=
  s*v (x-h) + (1-2*s)*v x + s*v (x+h)

lemma bounds (h s : ℝ) (hs : 0 < s) (hl : s ≤ 1/2) (v : ℝ → ℝ) (m M : ℝ)
    (hv : ∀ x, v x ∈ Icc m M) (x : ℝ) : S h s v x ∈ Icc m M := by
  have w : 0 ≤ 1-2*s := by linarith
  unfold S
  constructor
  · linarith [mul_le_mul_of_nonneg_left (hv (x-h)).1 hs.le,
      mul_le_mul_of_nonneg_left (hv x).1 w, mul_le_mul_of_nonneg_left (hv (x+h)).1 hs.le]
  · linarith [mul_le_mul_of_nonneg_left (hv (x-h)).2 hs.le,
      mul_le_mul_of_nonneg_left (hv x).2 w, mul_le_mul_of_nonneg_left (hv (x+h)).2 hs.le]

theorem certificate (h k : ℝ) (hh : 0 < h) (hk : 0 < k) :
    let s := k/h^2
    (s ≤ 1/2 → ∀ (v : ℝ → ℝ) (m M : ℝ), (∀ x, v x ∈ Icc m M) →
      ∀ x, S h s v x ∈ Icc m M) ∧
    (s ≤ 1/2 → ∀ (u : ℝ → ℝ → ℝ) (T M : ℝ), Solution u T M →
      ∀ n : ℕ, n*k ≤ T → ∀ x : ℝ,
        |(S h s)^[n] (fun y => u y 0) x - u x (n*k)| ≤ n*k*M*(k/2 + h^2/12)) ∧
    (1/2 < s → 1-4*s < -1 ∧ ∀ (n : ℕ) (x : ℝ),
      (S h s)^[n] (fun y => cos (π*y/h)) x = (1-4*s)^n*cos (π*x/h)) := by
  intro s
  have hs : 0 < s := by unfold s; positivity
  refine ⟨bounds h s hs, ?_, ?_⟩
  · intro hl u T M U n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hT x
      rw [Nat.cast_succ, add_mul, one_mul] at hT ⊢
      let t := (n:ℝ)*k
      let B := t*M*(k/2+h^2/12)
      let f := fun y => u y 0
      let e := fun y => (S h s)^[n] f y - u y t
      have eb := bounds h s hs hl e (-B) B
        (fun y => abs_le.mp (ih (by linarith) y)) x
      have et := residual U x t (t+k) h hh ⟨by unfold t; positivity, by unfold t; linarith⟩
        ⟨by unfold t; positivity,hT⟩ (by linarith)
      rw [add_sub_cancel_left, abs_of_pos hk] at et
      have a := abs_le.mp et
      rw [Function.iterate_succ_apply']
      change |S h s ((S h s)^[n] f) x - u x (t+k)| ≤ (t+k)*M*(k/2+h^2/12)
      simp only [mem_Icc,S,e,B,s] at eb ⊢
      apply abs_le.mpr
      constructor <;> linarith
  · intro big
    refine ⟨by linarith, ?_⟩
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply', S, ih, ih, ih, pow_succ,
        show π*(x-h)/h = π*x/h - π by field_simp; ring,
        show π*(x+h)/h = π*x/h + π by field_simp; ring,
        cos_sub_pi, cos_add_pi]
      ring

end
end Arche.Lessons.Astra.AnaGridComputation1.Explicit
