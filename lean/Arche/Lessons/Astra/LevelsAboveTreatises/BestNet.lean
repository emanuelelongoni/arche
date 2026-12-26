import Mathlib

namespace Arche.Lessons.Astra.LevelsAboveTreatises.BestNet
open Finset
noncomputable section
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

/-- Orient each thread arbitrarily and allow negative currents. -/
structure Net (V E : Type*) where
  l : E → V
  r : E → V
  w : E → ℝ
  pos : ∀ i, 0 < w i

variable (G : Net V E) (s t : V)
def drop (p : V → ℝ) (i : E) := p (G.l i) - p (G.r i)
def flux (f : E → ℝ) (v : V) :=
  ∑ i, ((if G.l i = v then f i else 0) - (if G.r i = v then f i else 0))
def Flow (f : E → ℝ) (F : ℝ) :=
  flux G f s = F ∧ ∀ v, v ≠ s → v ≠ t → flux G f v = 0

lemma collect (f : E → ℝ) (p : V → ℝ) :
    ∑ i, f i * drop G p i = ∑ v, flux G f v * p v := by
  simp only [flux,sum_mul]
  rw [sum_comm (s := (univ : Finset V))]
  refine sum_congr rfl fun i _ => ?_
  simp [drop,sub_mul,sum_sub_distrib,mul_sub]

theorem line (f : E → ℝ) (F : ℝ) (h : Flow G s t f F) (p : V → ℝ) :
    ∑ i, f i * drop G p i = F * (p s - p t) := by
  let q := fun v => p v - p t
  have eq : drop G p = drop G q := by ext i; simp [drop,q]
  rw [eq,collect,sum_eq_single_of_mem s (mem_univ _),h.1]
  · rfl
  · intro v _ hv
    by_cases ht : v = t
    · simp [ht,q]
    rw [h.2 _ hv ht,zero_mul]

def P (p : V → ℝ) := ∑ i, G.w i * (drop G p i)^2
def Q (f : E → ℝ) := ∑ i, (f i)^2 / G.w i
def current (p : V → ℝ) (i : E) := G.w i * drop G p i

theorem squeeze (p : V → ℝ) (f : E → ℝ) (hs : p s = 1) (ht : p t = 0)
    (hf : Flow G s t f 1) : 0 < Q G f ∧ 1/Q G f ≤ P G p := by
  have aux := sum_mul_sq_le_sq_mul_sq univ (fun i => f i / Real.sqrt (G.w i))
    (fun i => Real.sqrt (G.w i) * drop G p i)
  have e (i : E) : f i / Real.sqrt (G.w i) * (Real.sqrt (G.w i) * drop G p i) =
      f i * drop G p i := by
    rw [← mul_assoc,div_mul_cancel₀ _ (Real.sqrt_pos.mpr (G.pos i)).ne']
  have a (i : E) : (f i / Real.sqrt (G.w i))^2 = (f i)^2 / G.w i := by
    rw [div_pow, Real.sq_sqrt (G.pos i).le]
  have b (i : E) : (Real.sqrt (G.w i) * drop G p i)^2 = G.w i * (drop G p i)^2 := by
    rw [mul_pow, Real.sq_sqrt (G.pos i).le]
  simp only [a,b,e,line G s t f 1 hf p,hs,ht,sub_zero,one_mul,one_pow] at aux
  change 1 ≤ Q G f * P G p at aux
  have hq : 0 ≤ Q G f := sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (G.pos i).le
  have hp : 0 < Q G f := lt_of_le_of_ne hq (by intro h; rw [← h,zero_mul] at aux; norm_num at aux)
  exact ⟨hp,(div_le_iff₀ hp).mpr (by rw [mul_comm]; exact aux)⟩

end
end Arche.Lessons.Astra.LevelsAboveTreatises.BestNet
