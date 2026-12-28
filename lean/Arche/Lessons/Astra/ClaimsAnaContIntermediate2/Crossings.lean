import Mathlib

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsAnaContIntermediate2.Crossings
noncomputable section

open Set

theorem walk (U D : ℝ → ℝ) (L : ℝ) (hL : 0 < L)
    (hu : ContinuousOn U (Icc 8 18)) (hd : ContinuousOn D (Icc 8 18))
    (u : U 8 = 0) (v : U 18 = L) (d : D 8 = L) (e : D 18 = 0) :
    ∃ t ∈ Icc (8:ℝ) 18, U t = D t := by
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc (by norm_num) (hu.sub hd)
    (show (0:ℝ) ∈ Icc (U 8 - D 8) (U 18 - D 18) by simp [u,v,d,e,hL.le])
  exact ⟨t,ht,sub_eq_zero.mp eq⟩

open Real in
theorem equator (f : ℝ → ℝ) (h : Continuous f) (p : ∀ x, f (x+2*π) = f x) :
    let g := fun x => f x - f (x+π)
    g π = -g 0 ∧ ∃ x ∈ Icc 0 π, f x = f (x+π) := by
  let g := fun x => f x - f (x+π)
  have e : g π = -g 0 := by
    simp [g,← two_mul,show f (2*π) = f 0 by simpa using p 0]
  have hg : ContinuousOn g (Icc 0 π) := by unfold g; fun_prop
  have z : (0:ℝ) ∈ g '' Icc 0 π := by
    rcases le_total (g 0) 0 with l|l
    · exact intermediate_value_Icc pi_pos.le hg ⟨l,by rw [e]; linarith⟩
    · exact intermediate_value_Icc' pi_pos.le hg ⟨by rw [e]; linarith,l⟩
  obtain ⟨x,hx,hz⟩ := z
  exact ⟨e,x,hx,sub_eq_zero.mp hz⟩

def diff (x : ℝ) := (2:ℝ)^x - 3*x

theorem two_solutions :
    Continuous diff ∧ diff 0 = 1 ∧ diff 1 = -1 ∧ diff 3 = -1 ∧ diff 4 = 4 ∧
    ∃ x ∈ Ioo (0:ℝ) 1, ∃ y ∈ Ioo (3:ℝ) 4, (2:ℝ)^x = 3*x ∧ (2:ℝ)^y = 3*y := by
  have h : Continuous diff := by unfold diff; fun_prop
  have a : diff 0 = 1 := by norm_num [diff]
  have b : diff 1 = -1 := by norm_num [diff]
  have c : diff 3 = -1 := by norm_num [diff,Real.rpow_ofNat]
  have d : diff 4 = 4 := by norm_num [diff,Real.rpow_ofNat]
  obtain ⟨x,hx,ex⟩ := intermediate_value_Ioo' zero_le_one h.continuousOn
    (show (0:ℝ) ∈ Ioo (diff 1) (diff 0) by norm_num [a,b])
  obtain ⟨y,hy,ey⟩ := intermediate_value_Ioo (by norm_num : (3:ℝ) ≤ 4) h.continuousOn
    (show (0:ℝ) ∈ Ioo (diff 3) (diff 4) by norm_num [c,d])
  exact ⟨h,a,b,c,d,x,hx,y,hy,sub_eq_zero.mp ex,sub_eq_zero.mp ey⟩


theorem problems (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 1)) :
    ((∀ x ∈ Icc (0:ℝ) 1, ∃ q : ℚ, f x = q) →
      ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, f x = f y) ∧
    (f 0 = 0 → f 1 = 0 → ∀ m ∈ Icc (0:ℝ) 1, ∀ v c, f m = v → 0 < c → c < v →
      ∃ x ∈ Ioo 0 m, ∃ y ∈ Ioo m 1, f x = c ∧ f y = c) := by
  constructor
  · intro rat
    have le (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) : f y ≤ f x := by
      by_contra! h
      obtain ⟨r,ir,l,u⟩ := exists_irrational_btwn h
      obtain ⟨t,ht,e⟩ := isPreconnected_Icc.intermediate_value hx hy hf
        (show r ∈ Icc (f x) (f y) from ⟨l.le,u.le⟩)
      obtain ⟨q,hq⟩ := rat t ht
      exact ir.ne_rat q (e.symm.trans hq)
    exact fun x hx y hy => le_antisymm (le y hy x hx) (le x hx y hy)
  · intro a b m hm v c e l u
    obtain ⟨x,hx,ex⟩ := intermediate_value_Ioo hm.1
      (hf.mono (Icc_subset_Icc le_rfl hm.2))
      (show c ∈ Ioo (f 0) (f m) by rw [a,e]; exact ⟨l,u⟩)
    obtain ⟨y,hy,ey⟩ := intermediate_value_Ioo' hm.2
      (hf.mono (Icc_subset_Icc hm.1 le_rfl))
      (show c ∈ Ioo (f 1) (f m) by rw [b,e]; exact ⟨l,u⟩)
    exact ⟨x,hx,y,hy,ex,ey⟩

end
end Arche.Lessons.Astra.ClaimsAnaContIntermediate2.Crossings
