import Mathlib

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaContractLagrangePriceOfAFence2.Count

abbrev E := ℝ × ℝ
def f (p : E) : ℝ := p.1 ^ 2 + p.2
def g (p : E) : ℝ := p.1 ^ 2 + p.2 ^ 2
def candidates := {p : E | g p = 1 ∧ ∃ l : ℝ, fderiv ℝ f p = l • fderiv ℝ g p}

lemma equations (p : E) (l : ℝ) :
    fderiv ℝ f p = l • fderiv ℝ g p ↔ 2*p.1 = 2*l*p.1 ∧ 1 = 2*l*p.2 := by
  have a := hasFDerivAt_fst (𝕜 := ℝ) (p := p)
  have b := hasFDerivAt_snd (𝕜 := ℝ) (p := p)
  have df (v : E) : fderiv ℝ f p v = 2*p.1*v.1 + v.2 := by
    unfold f
    simp only [sq]
    change fderiv ℝ ((Prod.fst : E → ℝ) * Prod.fst + Prod.snd) p v = _
    rw [((a.mul a).add b).fderiv]
    simp
    ring
  have dg (v : E) : fderiv ℝ g p v = 2*p.1*v.1 + 2*p.2*v.2 := by
    unfold g
    simp only [sq]
    change fderiv ℝ ((Prod.fst : E → ℝ) * Prod.fst + Prod.snd * Prod.snd) p v = _
    rw [((a.mul a).add (b.mul b)).fderiv]
    simp
    ring
  constructor
  · intro e
    have h (v : E) := DFunLike.congr_fun e v
    have h₁ := h (1,0)
    have h₂ := h (0,1)
    simp [df,dg] at h₁ h₂
    constructor <;> linarith
  · rintro ⟨hx,hy⟩
    apply ContinuousLinearMap.ext
    intro v
    change fderiv ℝ f p v = l * fderiv ℝ g p v
    rw [df,dg]
    linear_combination v.1 * hx + v.2 * hy

def r := √3 / 2
lemma r_sq : r ^ 2 = 3 / 4 := by
  rw [r,div_pow,Real.sq_sqrt (by norm_num)]
  norm_num

lemma listed : candidates = {(0,1), (0,-1), (r,1/2), (-r,1/2)} := by
  ext ⟨x,y⟩
  simp only [candidates,Set.mem_ofPred_eq,g,equations,Set.mem_insert_iff,Set.mem_singleton_iff,
    Prod.mk.injEq]
  constructor
  · rintro ⟨hc,l,hx,hy⟩
    by_cases h : x = 0
    · subst x
      have e : (y-1)*(y+1) = 0 := by linarith
      rcases mul_eq_zero.mp e with a|a
      · exact .inl ⟨rfl,by linarith⟩
      · exact .inr (.inl ⟨rfl,by linarith⟩)
    have el : l = 1 := by
      have : 2 = 2*l := mul_right_cancel₀ h hx
      linarith
    subst l
    have ey : y = 1/2 := by linarith
    subst y
    have e : (x-r)*(x+r) = 0 := by linarith [r_sq]
    rcases mul_eq_zero.mp e with a|a
    · exact .inr (.inr (.inl ⟨by linarith,rfl⟩))
    · exact .inr (.inr (.inr ⟨by linarith,rfl⟩))
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact ⟨by norm_num,1/2,by norm_num,by norm_num⟩
    · exact ⟨by norm_num,-1/2,by norm_num,by norm_num⟩
    · exact ⟨by norm_num [r_sq],1,by ring,by norm_num⟩
    · exact ⟨by norm_num [r_sq],1,by ring,by norm_num⟩

theorem certificate :
    candidates.ncard = 4 ∧
    IsGreatest (f '' {p | g p = 1}) (5/4) ∧ IsLeast (f '' {p | g p = 1}) (-1) ∧
    f (0,1) = 1 ∧ f (0,-1) = -1 ∧ f (r,1/2) = 5/4 ∧ f (-r,1/2) = 5/4 := by
  have rp : 0 < r := by unfold r; positivity
  refine ⟨?_, ⟨⟨(r,1/2), ?_, ?_⟩,?_⟩, ⟨⟨(0,-1),?_,?_⟩,?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [listed]
    norm_num [Set.ncard_insert_of_notMem, rp.ne, rp.ne', show r ≠ -r by linarith]
  all_goals try norm_num [Set.mem_ofPred_eq,f,g,r_sq]; done
  · rintro _ ⟨⟨x,y⟩,h,rfl⟩
    simp only [Set.mem_ofPred_eq,g] at h
    change x^2 + y ≤ 5/4
    nlinarith [sq_nonneg (y-1/2)]
  · rintro _ ⟨⟨x,y⟩,h,rfl⟩
    simp only [Set.mem_ofPred_eq,g] at h
    change -1 ≤ x^2 + y
    nlinarith [sq_nonneg (y+1)]

end Arche.Lessons.Astra.ClaimsDevAnaContractLagrangePriceOfAFence2.Count
