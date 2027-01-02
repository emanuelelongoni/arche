import Arche.Lessons.ComplexAnalysis.Goursat

namespace Arche.Lessons.Astra.ClaimsDevAnaComplexGoursatRoundTrip2.Triangles

open Arche.Lessons.ComplexAnalysis.Goursat

def Child (T S : Tri) : Prop := S = T.A ∨ S = T.B ∨ S = T.C ∨ S = T.D

def Worst (f : ℂ → ℂ) (T S : Tri) : Prop :=
  Child T S ∧ ∀ R, Child T R → ‖R.J f‖ ≤ ‖S.J f‖

theorem exists_worst (f : ℂ → ℂ) (T : Tri) : ∃ S, Worst f T S := by
  classical
  let parts : Finset Tri := {T.A, T.B, T.C, T.D}
  obtain ⟨S, hs, hmax⟩ := parts.exists_max_image (fun R => ‖R.J f‖)
    ⟨T.A, by simp [parts]⟩
  refine ⟨S, by simpa [parts, Child] using hs, fun R hr => hmax R ?_⟩
  simpa [parts, Child] using hr

private theorem step {f : ℂ → ℂ} {T S : Tri} (hc : ContinuousOn f T.K)
    (h : Worst f T S) :
    ContinuousOn f S.K ∧ S.P = T.P / 2 ∧ ‖T.J f‖ ≤ 4 * ‖S.J f‖ := by
  obtain ⟨sub, per⟩ := T.children h.1
  refine ⟨hc.mono sub, per, ?_⟩
  rw [T.split hc]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (h.2 T.A (by simp [Child]))
        (h.2 T.B (by simp [Child])))) (h.2 T.C (by simp [Child]))))
    (h.2 T.D (by simp [Child]))).trans ?_)
  exact le_of_eq (by ring)

/-- Every way of breaking ties gives the same perimeter and the stated guarantee. -/
theorem three_times_the_worst (f : ℂ → ℂ) (T U V W : Tri) (hc : ContinuousOn f T.K)
    (hp : T.P = 8) (hj : T.J f = 64)
    (hu : Worst f T U) (hv : Worst f U V) (hw : Worst f V W) :
    W.P = 1 ∧ 1 ≤ ‖W.J f‖ := by
  obtain ⟨cu, pu, ju⟩ := step hc hu
  obtain ⟨cv, pv, jv⟩ := step cu hv
  obtain ⟨_, pw, jw⟩ := step cv hw
  rw [hj, Complex.norm_ofNat] at ju
  constructor
  · rw [pw, pv, pu, hp]
    norm_num
  · linarith only [ju, jv, jw]

private theorem outside {T : Tri} {p : ℂ} {a b c : ℝ} (h : T.Address p a b c)
    (hn : a < 0 ∨ b < 0 ∨ c < 0) : p ∉ T.K := by
  intro hp
  obtain ⟨u,v,w,hu,hv,hw,e,q⟩ := T.bary hp
  obtain ⟨rfl,rfl,rfl⟩ := h u v w e q
  grind

/-- At each cut, the other three children have zero integral. -/
theorem corner_bound {f : ℂ → ℂ} {p : ℂ} (T : Tri) (ha : T.Address p 1 0 0)
    (hc : ContinuousOn f T.K) (hb : ∀ w ∈ T.K, ‖f w‖ ≤ 5) (hp : 0 < T.P)
    (hz : ∀ S : Tri, S.K ⊆ T.K → S.P < T.P → p ∉ S.K → S.J f = 0)
    (n : ℕ) : ‖T.J f‖ ≤ 5 * (T.P / 2^n) := by
  induction n generalizing T with
  | zero => simpa using T.estimate hb
  | succ n ih =>
    obtain ⟨a,b,c,d⟩ := T.addresses ha
    norm_num at a
    have zero (S : Tri) (h : Child T S) : p ∉ S.K → S.J f = 0 := by
      obtain ⟨sub, per⟩ := T.children h
      exact hz S sub (by rw [per]; linarith)
    rw [T.split hc, zero T.B (by simp [Child]) (outside b (by norm_num)),
      zero T.C (by simp [Child]) (outside c (by norm_num)),
      zero T.D (by simp [Child]) (outside d (by norm_num)), add_zero, add_zero, add_zero]
    obtain ⟨sub, per⟩ := T.children (S := T.A) (by simp)
    have h := ih T.A a (hc.mono sub) (fun w hw => hb w (sub hw))
      (by rw [per]; positivity) (fun S hs hlt => hz S (hs.trans sub) (by linarith))
    rw [per] at h
    exact h.trans (le_of_eq (by rw [pow_succ, div_div, mul_comm (2:ℝ) (2^n)]))

/-- Label the bad vertex first. Non-collinearity makes its coordinates unique. -/
theorem one_bad_corner (T : Tri) (f : ℂ → ℂ) (ht : ¬ Collinear ℝ {T.x,T.y,T.z})
    (hc : ContinuousOn f T.K) (hb : ∀ w ∈ T.K, ‖f w‖ ≤ 5) (hp : T.P = 16)
    (hz : ∀ S : Tri, S.K ⊆ T.K → S.P < T.P → T.x ∉ S.K → S.J f = 0) :
    (‖T.J f‖ ≤ 5 * (T.P / 2^2) ∧ 5 * (T.P / 2^2) = 20) ∧
    (‖T.J f‖ ≤ 5 * (T.P / 2^4) ∧ 5 * (T.P / 2^4) = 5) := by
  have ha : T.Address T.x 1 0 0 := by
    intro u v w s t
    have H := (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ
      ![T.x,T.y,T.z]).mp (affineIndependent_iff_not_collinear_set.mpr ht)
    have l : ∑ i : Fin 3, ![u,v,w] i = 1 := by simpa [Fin.sum_univ_succ,add_assoc] using s
    have r : ∑ i : Fin 3, ![(1:ℝ),0,0] i = 1 := by simp [Fin.sum_univ_succ]
    have eq := H _ _ l r (by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ l,
        Finset.affineCombination_eq_linear_combination _ _ _ r]
      simpa [Fin.sum_univ_succ,add_assoc] using t)
    exact ⟨congrFun eq 0,congrFun eq 1,congrFun eq 2⟩
  have h := corner_bound T ha hc hb (by rw [hp]; norm_num) hz
  exact ⟨⟨h 2, by norm_num [hp]⟩, ⟨h 4, by norm_num [hp]⟩⟩

end Arche.Lessons.Astra.ClaimsDevAnaComplexGoursatRoundTrip2.Triangles
