import Arche.Lessons.Next.N1Gaussian.Discs

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevRingQuadraticDiscsFillTheHoles2.Grids
open Arche.QuadraticNorm Arche.Lessons.Next.N1Gaussian.Discs

def rect (n : ℕ) : ℂ := Real.sqrt n * Complex.I
def fine (n : ℕ) : ℂ := (1+rect n)/2
def r (n : ℕ) : ℝ := Real.sqrt (1+(n:ℝ))/2

def Covers (w : ℂ) := ∀ z : ℂ, ∃ x y : ℤ, ‖z - (x+y*w)‖ < 1
def Radius (w : ℂ) (a : ℝ) :=
  (∀ z : ℂ, ∃ x y : ℤ, ‖z - (x+y*w)‖ ≤ a) ∧
  (∃ z : ℂ, ∀ x y : ℤ, a ≤ ‖z - (x+y*w)‖)

lemma test {w : ℂ} {a : ℝ} (h : Radius w a) : Covers w ↔ a < 1 := by
  constructor
  · intro c
    obtain ⟨z,hz⟩ := h.2
    obtain ⟨x,y,hxy⟩ := c z
    exact (hz x y).trans_lt hxy
  · intro ha z
    obtain ⟨x,y,hxy⟩ := h.1 z
    exact ⟨x,y,hxy.trans_lt ha⟩

lemma rsq (n : ℕ) : r n ^ 2 = (1+(n:ℝ))/4 := by
  rw [r,div_pow,Real.sq_sqrt (by positivity)]
  norm_num

lemma rectangular (n : ℕ) (hn : 0 < n) : Radius (rect n) (r n) := by
  have e (q : L n) : embed n q = q.re + q.im * rect n := by
    simp [embed,Zsqrtd.lift_apply_apply,rect]
  have hr : 0 < r n := by unfold r; positivity
  constructor
  · intro z
    have h := (nearest hn z).2
    rw [e,← rsq] at h
    exact ⟨_,_,by nlinarith⟩
  · refine ⟨⟨1/2,Real.sqrt n/2⟩,fun x y => ?_⟩
    have h := midpoint hn (⟨x,y⟩ : L n)
    rw [e,← rsq] at h
    exact le_of_sq_le_sq h (norm_nonneg _)

lemma finer (n : ℕ) (hn : 1 ≤ n) : Radius (fine n) (ρ n) := by
  constructor
  · intro z
    obtain ⟨x,y,h⟩ := Arche.Lessons.Next.N1Gaussian.Discs.near hn z
    exact ⟨x,y,le_of_sq_le_sq h (ρ_pos hn).le⟩
  · exact ⟨⟨1/2,v₀ n⟩,fun x y => le_of_sq_le_sq (worst hn x y) (norm_nonneg _)⟩

theorem which_grids_have_holes :
    (∀ n, 0 < n → Radius (rect n) (Real.sqrt (1+n)/2)) ∧
    (∀ n, 0 < n → Radius (fine n) ((n+1)/(4*Real.sqrt n))) ∧
    ¬Covers (rect 3) ∧ Covers (rect 2) ∧ Covers (fine 7) ∧ ¬Covers (rect 7) ∧
    Covers (fine 11) ∧ ¬Covers (fine 15) ∧
    r 3 = 1 ∧ r 7 = Real.sqrt 2 ∧
    (0.755 < ρ 7 ∧ ρ 7 < 0.756) ∧ (0.904 < ρ 11 ∧ ρ 11 < 0.905) ∧
    (1.032 < ρ 15 ∧ ρ 15 < 1.033) := by
  have hr (n : ℕ) : 0 < r n := by unfold r; positivity
  have h3 := rsq 3
  have h2 := rsq 2
  have h7 := rsq 7
  have f7 := ρ_sq (m := 7)
  have f11 := ρ_sq (m := 11)
  have f15 := ρ_sq (m := 15)
  norm_num at h3 h2 h7 f7 f11 f15
  have t := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have h := Real.sqrt_nonneg 2
  have a := hr 3
  have h3pos : r 3 = 1 := h3.resolve_right (by linarith)
  have b := hr 7
  have c := ρ_pos (m := 7) (by decide)
  have d := ρ_pos (m := 11) (by decide)
  have e := ρ_pos (m := 15) (by decide)
  refine ⟨rectangular,finer,?_⟩
  rw [test (rectangular 3 (by decide)), test (rectangular 2 (by decide)),
    test (finer 7 (by decide)), test (rectangular 7 (by decide)),
    test (finer 11 (by decide)), test (finer 15 (by decide))]
  repeat' constructor
  all_goals nlinarith

end Arche.Lessons.Astra.ClaimsDevRingQuadraticDiscsFillTheHoles2.Grids
