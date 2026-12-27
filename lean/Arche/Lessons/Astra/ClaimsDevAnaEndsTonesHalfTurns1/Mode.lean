import Arche.Lessons.Astra.ClaimsDevAnaEndsTonesHalfTurns1.Series
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaEndsTonesHalfTurns1.Mode

open Set Continuity Series
noncomputable section

def eigen (L : ℝ) : Prop :=
  ∃ u U : ℝ → ℝ, u 0 = 0 ∧ u 1 = 0 ∧ (∃ t ∈ Icc (0:ℝ) 1, u t ≠ 0) ∧
    (∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt u (U t / (1/7+t)) (Icc 0 1) t) ∧
    (∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt U (-L * u t) (Icc 0 1) t)

def W (z : ℝ) := J z * J z - 2 * (J z * G z - H z * F z)

lemma wronskian (a : ℝ) (ha : 0 < a) (ha' : a < 94.95) : W a = 1 := by
  have c : ContinuousOn W (Icc 0 a) := by
    obtain ⟨cj,ch⟩ := Continuity.series
    obtain ⟨cf,cg⟩ := Series.continuous
    exact ((cj.mul cj).sub (continuousOn_const.mul ((cj.mul cg).sub
      (ch.mul cf)))).mono (Icc_subset_Icc_right ha'.le)
  have d (z : ℝ) (hz : z ∈ Ioo 0 a) : HasDerivAt W 0 z := by
    obtain ⟨dj,df,dh,dg⟩ := derivs z hz.1 (hz.2.trans ha')
    convert (dj.mul dj).sub (((dj.mul dg).sub (dh.mul df)).const_mul 2) using 1
    · rfl
    ring
  obtain ⟨z,_,h⟩ := exists_hasDerivAt_eq_slope W (fun _ => 0) ha c d
  have e := (div_eq_zero_iff.mp h.symm).resolve_right (sub_ne_zero.mpr ha.ne')
  rw [sub_eq_zero.mp e]
  obtain ⟨j,h',f,g⟩ := initial
  simp [W,j,h',f,g]

def y (a z : ℝ) := J a * (Real.log (z/a)*J z - 2*H z) + 2*H a*J z
def V (a z : ℝ) := J a * (J z + Real.log (z/a)*F z - 2*G z) + 2*H a*F z

lemma system (a z : ℝ) (ha : 0 < a) (hz : 0 < z) (hu : z < 94.95) :
    HasDerivAt (y a) (V a z / z) z ∧ HasDerivAt (V a) (-y a z) z := by
  obtain ⟨dj,df,dh,dg⟩ := derivs z hz hu
  have dl : HasDerivAt (fun t => Real.log (t/a)) (1/z) z := by
    convert ((hasDerivAt_id' z).div_const a).log (div_pos hz ha).ne' using 1
    field_simp
  constructor
  · convert ((((dl.mul dj).sub (dh.const_mul 2)).const_mul (J a)).add
      (dj.const_mul (2*H a))) using 1
    · rfl
    unfold V
    ring
  · convert (((dj.add (dl.mul df)).sub (dg.const_mul 2)).const_mul (J a)).add
      (df.const_mul (2*H a)) using 1
    · rfl
    unfold y
    ring

theorem hit {L : ℝ} (hl : 0 < L) (hu : L < 83) (h : det L = 0) : eigen L := by
  let a := L/7
  let z (x : ℝ) := L*(1/7+x)
  have ha : 0 < a := by unfold a; positivity
  have e : z 0 = a := by unfold z a; ring
  have f : z 1 = 8*L/7 := by unfold z; ring
  have dz (x : ℝ) : HasDerivAt z L x := by
    simpa using ((hasDerivAt_id' x).const_add (1/7)).const_mul L
  have sy (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :=
    system a (z x) ha (mul_pos hl (by linarith [hx.1]))
      (by unfold z; nlinarith [hx.2])
  have du (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      HasDerivWithinAt (y a ∘ z) (V a (z x) / (1/7+x)) (Icc 0 1) x := by
    convert ((sy x hx).1.comp x (dz x)).hasDerivWithinAt using 1
    have pos : 0 < 1/7+x := by linarith [hx.1]
    unfold z
    field_simp
  refine ⟨y a ∘ z, V a ∘ z, ?_, ?_, ?_, du, ?_⟩
  · simp [e,y,div_self ha.ne']
    ring
  · rw [Function.comp_apply, f, y, show 8*L/7/a = 8 by unfold a; field_simp]
    unfold a
    unfold det at h
    linarith
  · by_contra! hz
    have m : (0:ℝ) ∈ Icc (0:ℝ) 1 := by simp
    have un := uniqueDiffOn_Icc zero_lt_one 0 m
    have q := (du 0 m).derivWithin un
    have r := ((hasDerivWithinAt_const (0:ℝ) (Icc (0:ℝ) 1) (0:ℝ)).congr_of_mem hz m).derivWithin un
    rw [r] at q
    have v : V a a = 1 := by
      rw [← wronskian a ha (by unfold a; linarith), V,W,div_self ha.ne', Real.log_one]
      ring
    norm_num [e,v] at q
  · intro x hx
    convert ((sy x hx).2.comp x (dz x)).hasDerivWithinAt using 1
    simp only [Function.comp_apply]
    ring
end

end Arche.Lessons.Astra.ClaimsDevAnaEndsTonesHalfTurns1.Mode
