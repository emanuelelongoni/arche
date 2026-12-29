import Arche.Lessons.Pde.Burgers

namespace Arche.Lessons.Astra.ClaimsDevAnaSpreadShockTwoFilms1.Characteristics
open Set Arche.Lessons.Pde.Burgers

variable {T : ℝ} {f : ℝ → ℝ} {u : Plane → ℝ} {D : Plane → Plane →L[ℝ] ℝ}

lemma horizontal (h : Solution f (Ico 0 T) u D) (x t : ℝ) (ht : t ∈ Ico 0 T) :
    HasDerivAt (fun z => u (z,t)) (D (x,t) (1,0)) x :=
  (h.diff (x,t) ht).comp_hasDerivAt x
    ((hasDerivAt_id' x).prodMk (hasDerivAt_const x t))
    (Filter.Eventually.of_forall fun _ => ht)

theorem certificate (h : Solution f (Ico 0 T) u D) (y t : ℝ) (ht : 0 ≤ t) (htT : t < T) :
    u (y + t*f y,t) = f y ∧ 0 < 1 + t*deriv f y ∧
    HasDerivAt (fun x => u (x,t)) (deriv f y / (1+t*deriv f y)) (y+t*f y) := by
  have d := horizontal h y 0 ⟨le_rfl,ht.trans_lt htT⟩
  simp only [h.initial] at d
  have chain (s : ℝ) (hs : s ∈ Icc 0 t) :
      D (y+s*f y,s) (1,0) * (1+s*deriv f y) = deriv f y := by
    have he : (fun x => u (x,s)) ∘ ((fun z => z) + fun z => s*f z) = f :=
      funext fun z => travel h z s hs.1 (fun _ hr => ⟨hr.1,hr.2.trans_lt (hs.2.trans_lt htT)⟩)
    have dg := (hasDerivAt_id' y).add (d.differentiableAt.hasDerivAt.const_mul s)
    have dh := (horizontal h (y+s*f y) s ⟨hs.1,hs.2.trans_lt htT⟩).comp y dg
    rw [he] at dh
    exact dh.deriv.symm
  have pos : 0 < 1+t*deriv f y := by
    by_contra! bad
    obtain ⟨s,hs,hs0⟩ := intermediate_value_Icc' ht
      (show ContinuousOn (fun x => 1+x*deriv f y) (Icc 0 t) by fun_prop)
      (show (0:ℝ) ∈ Icc (1+t*deriv f y) (1+0*deriv f y) from ⟨bad,by simp⟩)
    change 1+s*deriv f y = 0 at hs0
    have e := chain s hs
    rw [hs0,mul_zero] at e
    simp [← e] at hs0
  refine ⟨travel h y t ht (fun _ hs => ⟨hs.1,hs.2.trans_lt htT⟩),pos,?_⟩
  rw [← (eq_div_iff pos.ne').mpr (chain t ⟨ht,le_rfl⟩)]
  exact horizontal h _ _ ⟨ht,htT⟩

end Arche.Lessons.Astra.ClaimsDevAnaSpreadShockTwoFilms1.Characteristics
