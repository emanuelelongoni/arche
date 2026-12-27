import Mathlib

open Filter Topology Set
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaContractImplicitFunctionLinesThatCross2.Crossing


theorem no_smooth_solution (F : ℝ × ℝ → ℝ) (a b : ℝ)
    (hf : DifferentiableAt ℝ F (a,b))
    (hy : fderiv ℝ F (a,b) (0,1) = 0) (hx : fderiv ℝ F (a,b) (1,0) ≠ 0) :
    ¬ ∃ g : ℝ → ℝ, DifferentiableAt ℝ g a ∧ g a = b ∧ ∀ᶠ x in 𝓝 a, F (x,g x) = 0 := by
  rintro ⟨g,hg,rfl,h⟩
  have hc := hf.hasFDerivAt.comp_hasDerivAt a ((hasDerivAt_id' a).prodMk hg.hasDerivAt)
  have he := hc.unique ((hasDerivAt_const a (0:ℝ)).congr_of_eventuallyEq
    (show F ∘ (fun x => (x,g x)) =ᶠ[𝓝 a] (fun _ => 0) from h))
  rw [show ((1,deriv g a) : ℝ × ℝ) = (1,0) + deriv g a • ((0,1) : ℝ × ℝ) by ext <;> simp,
    map_add, map_smul, hy, smul_zero, add_zero] at he
  exact hx he

def ground (x y : ℝ) := x^3 - 3*x + y^2

def Isolated (x y : ℝ) :=
  ∀ᶠ p : ℝ × ℝ in 𝓝 (x,y), ground p.1 p.2 = ground x y → p = (x,y)

def Tangent (x y u v : ℝ) :=
  ∃ X Y : ℝ → ℝ, X 0 = x ∧ Y 0 = y ∧ HasDerivAt X u 0 ∧ HasDerivAt Y v 0 ∧
    ∀ᶠ t in 𝓝 0, ground (X t) (Y t) = ground x y

def Crosses (x y : ℝ) :=
  ∃ u v w z, Tangent x y u v ∧ Tangent x y w z ∧ u*z - v*w ≠ 0

private theorem tangent {x y u v : ℝ} (h : Tangent x y u v) :
    ((3*x^2-3)*u + 2*y*v = 0) ∧ (Isolated x y → u = 0) := by
  obtain ⟨X,Y,hx,hy,hd,he,hh⟩ := h
  constructor
  · have hf := ((hd.fun_pow 3).fun_sub (hd.const_mul 3)).fun_add (he.fun_pow 2)
    have ht := hf.unique ((hasDerivAt_const 0 (ground x y)).congr_of_eventuallyEq hh)
    norm_num [hx,hy] at ht
    linarith
  · intro hi
    have hc : Tendsto (fun t => (X t,Y t)) (𝓝 0) (𝓝 (x,y)) := by
      simpa [hx,hy] using (hd.prodMk he).continuousAt.tendsto
    apply hd.unique ((hasDerivAt_const 0 x).congr_of_eventuallyEq ?_)
    filter_upwards [hc.eventually hi, hh] with t ht ht'
    exact congrArg Prod.fst (ht ht')

private theorem isolated_one : Isolated 1 0 := by
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
    (lt_mem_nhds (show 0 < ((1,0) : ℝ × ℝ).1 by norm_num))] with p hp
  change 0 < p.1 at hp
  intro h
  have he : (p.1 - 1)^2 * (p.1 + 2) + p.2^2 = 0 := by unfold ground at h; linarith
  have hx : p.1 = 1 := by
    by_contra hn
    have := mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hn)) (show 0 < p.1 + 2 by linarith)
    nlinarith [sq_nonneg p.2]
  rw [hx] at he
  exact Prod.ext hx (by norm_num at he; exact he)

private theorem isolated_necessary {x y : ℝ} (hi : Isolated x y) : x = 1 ∧ y = 0 := by
  let g := fun t : ℝ => t^3 - 3*t
  let c : ℝ := if y < 0 then -1 else 1
  have hc : c^2 = 1 := by unfold c; split <;> norm_num
  let Y := fun t => c * Real.sqrt (ground x y - g t)
  have he : Y x = y := by
    have h : ground x y - g x = y^2 := by unfold ground g; ring
    unfold Y c
    rw [h, Real.sqrt_sq_eq_abs]
    split
    · rename_i hh; rw [abs_of_neg hh]; ring
    · rename_i hh; rw [abs_of_nonneg (not_lt.mp hh), one_mul]
  have ht : Tendsto (fun t => (t,Y t)) (𝓝 x) (𝓝 (x,y)) := by
    have h : Continuous (fun t => (t,Y t)) := by unfold Y g; fun_prop
    simpa only [he] using h.continuousAt (x := x) |>.tendsto
  have hs : ∀ᶠ t in 𝓝[≠] x, ground x y < g t := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [ht.eventually hi] with t h
    intro hn
    by_contra! hl
    apply hn
    apply congrArg Prod.fst (h ?_)
    change g t + (c * Real.sqrt (ground x y - g t))^2 = ground x y
    rw [mul_pow, hc, one_mul, Real.sq_sqrt (sub_nonneg.mpr hl)]
    ring
  have hd := ((hasDerivAt_id' x).fun_pow 3).fun_sub ((hasDerivAt_id' x).const_mul 3)
  have hy : ground x y ≤ g x := ge_of_tendsto
    (hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (hs.mono fun _ h => h.le)
  have hy' : y = 0 := by unfold ground g at hy; nlinarith
  subst y
  have hl : IsLocalMin g x := by
    filter_upwards [eventually_nhdsWithin_iff.mp hs] with t h
    by_cases heq : t = x
    · exact le_of_eq (congrArg g heq.symm)
    · simpa [ground,g] using (h heq).le
  have hd' := hl.deriv_eq_zero
  unfold g at hd'
  rw [hd.deriv] at hd'
  norm_num at hd'
  have hx : (x-1)*(x+1) = 0 := by linarith
  refine ⟨?_,rfl⟩
  rcases mul_eq_zero.mp hx with h|h
  · linarith
  · have h' : x = -1 := by linarith
    subst x
    obtain ⟨t,ht,ht',ht''⟩ := (hs.and (Eventually.and self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (-1:ℝ) < 2 by norm_num))))).exists
    have hn : t ≠ -1 := ht'
    have ht2 : t < 2 := ht''
    unfold ground g at ht
    nlinarith [mul_nonneg (sq_nonneg (t+1)) (sub_nonneg.mpr ht2.le)]

private theorem crosses_left : Crosses (-1) 0 := by
  let X := fun t : ℝ => t - 1
  let Y := fun t : ℝ => t * Real.sqrt (3-t)
  have hd : HasDerivAt X 1 0 := (hasDerivAt_id' _).sub_const _
  have he : HasDerivAt Y (Real.sqrt 3) 0 := by
    have h := (hasDerivAt_id' (0:ℝ)).fun_mul
      (((hasDerivAt_id' (0:ℝ)).const_sub 3).sqrt (by norm_num))
    simpa [Y] using! h
  have hh : ∀ᶠ t in 𝓝 0, ground (X t) (Y t) = ground (-1) 0 := by
    filter_upwards [gt_mem_nhds (show (0:ℝ) < 3 by norm_num)] with t ht
    unfold ground X Y
    rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr (le_of_lt ht))]
    ring
  refine ⟨1,Real.sqrt 3,1,-Real.sqrt 3,⟨X,Y,by simp [X],by simp [Y],hd,he,hh⟩,
    ⟨X,-Y,by simp [X],by simp [Y],hd,he.neg,?_⟩,?_⟩
  · simpa [ground] using hh
  · have := Real.sqrt_pos.mpr (show (0:ℝ) < 3 by norm_num)
    linarith

theorem height_of_the_crossing (h : ℝ) :
    ((∃ x y, ground x y = h ∧ Crosses x y) ↔ h = 2) ∧
    ((∃ x y, ground x y = h ∧ Isolated x y) ↔ h = -2) := by
  constructor
  · constructor
    · rintro ⟨x,y,rfl,u,v,w,z,h₁,h₂,hn⟩
      obtain ⟨ha,hu⟩ := tangent h₁
      obtain ⟨hb,hw⟩ := tangent h₂
      have hx : (3*x^2-3)*(u*z-v*w) = 0 := by linear_combination z*ha - v*hb
      have hy : (2*y)*(u*z-v*w) = 0 := by linear_combination u*hb - w*ha
      have hy' : y = 0 := by linarith [(mul_eq_zero.mp hy).resolve_right hn]
      subst y
      have he : (x-1)*(x+1) = 0 := by linarith [(mul_eq_zero.mp hx).resolve_right hn]
      rcases mul_eq_zero.mp he with h|h
      · have : x = 1 := by linarith
        subst x
        simp [hu isolated_one, hw isolated_one] at hn
      · rw [show x = -1 by linarith]
        norm_num [ground]
    · rintro rfl
      exact ⟨-1,0,by norm_num [ground],crosses_left⟩
  · constructor
    · rintro ⟨x,y,rfl,hi⟩
      obtain ⟨rfl,rfl⟩ := isolated_necessary hi
      norm_num [ground]
    · rintro rfl
      exact ⟨1,0,by norm_num [ground],isolated_one⟩

end Arche.Lessons.Astra.ClaimsDevAnaContractImplicitFunctionLinesThatCross2.Crossing
end
