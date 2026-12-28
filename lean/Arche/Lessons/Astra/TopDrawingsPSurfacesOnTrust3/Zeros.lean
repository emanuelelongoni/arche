import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust3.Shared
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust3.Zeros
noncomputable section
open Set Shared
open scoped Real ContDiff

def point (k : ℤ) : ℝ × ℝ := (1/(π*k),0)

theorem points : line 0 ∩ arc wave = range point := by
  ext p
  constructor
  · rintro ⟨⟨x,_,rfl⟩,y,_,e⟩
    obtain ⟨rfl,h⟩ := Prod.mk.inj e
    change wave _ = 0 at h
    rw [wave,mul_eq_zero] at h
    obtain ⟨k,hk⟩ := Real.sin_eq_zero_iff.mp (h.resolve_left (Real.exp_ne_zero _))
    exact ⟨k,Prod.ext (by simp [point,mul_comm π,hk,graph]) rfl⟩
  · rintro ⟨k,rfl⟩
    have ha : 1 / (π * k) ∈ Icc (-1:ℝ) 1 := by
      by_cases hk : k = 0
      · simp [hk]
      apply abs_le.mp
      rw [abs_div,abs_one,abs_mul, abs_of_pos Real.pi_pos]
      have h : (1:ℝ) ≤ |(k:ℝ)| := by exact_mod_cast Int.one_le_abs hk
      exact div_le_self zero_le_one (one_le_mul_of_one_le_of_one_le (by linarith [Real.pi_gt_three]) h)
    have hz : wave (1 / (π * k)) = 0 := by
      apply mul_eq_zero.mpr
      exact Or.inr (Real.sin_eq_zero_iff.mpr ⟨k,by simp [mul_comm]⟩)
    exact ⟨⟨_,ha,rfl⟩,_,ha,Prod.ext rfl hz⟩

theorem many : (line 0 ∩ arc wave).Infinite ∧ IsTotallyDisconnected (line 0 ∩ arc wave) := by
  rw [points]
  refine ⟨infinite_range_of_injective ?_,(countable_range _).isTotallyDisconnected⟩
  intro k l e
  have h := congrArg Prod.fst e
  simpa [point,one_div,Real.pi_ne_zero] using h

def RegularArc (s : Set (ℝ × ℝ)) : Prop :=
  ∃ γ : ℝ → ℝ × ℝ, ContDiff ℝ ∞ γ ∧ Function.Injective γ ∧
    (∀ t, deriv γ t ≠ 0) ∧ γ '' Icc (0:ℝ) 1 = s

theorem regular (f : ℝ → ℝ) (h : ContDiff ℝ ∞ f) : RegularArc (arc f) := by
  let r (t : ℝ) := 2*t-1
  refine ⟨fun t => (r t,f (r t)), ?_, ?_, ?_, ?_⟩
  · unfold r
    fun_prop
  · intro x y e
    have e' : 2*x-1 = 2*y-1 := congrArg Prod.fst e
    linarith
  · intro t
    have ht : HasDerivAt r 2 t := by
      simpa only [mul_one] using (((hasDerivAt_id' t).const_mul 2).sub_const 1)
    have hd := ht.prodMk (((h.differentiable (by simp)) _).hasDerivAt.comp t ht)
    change deriv (fun t => (r t,(f ∘ r) t)) t ≠ 0
    rw [hd.deriv]
    simp
  · change (graph f ∘ r) '' Icc (0:ℝ) 1 = _
    have e : r '' Icc (0:ℝ) 1 = Icc (-1:ℝ) 1 := by
      ext t
      simp only [mem_image,mem_Icc,r]
      constructor
      · rintro ⟨s,⟨h1,h2⟩,rfl⟩
        constructor <;> linarith
      · rintro ⟨h1,h2⟩
        exact ⟨(t+1)/2,⟨by linarith,by linarith⟩,by ring⟩
    rw [Set.image_comp,e]
    rfl
end
end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust3.Zeros
