import Mathlib

open Set Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaOptimisationConvexRoadAndLand1.Minima

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E} {g : E → ℝ}

theorem m4 (hg : ConvexOn ℝ C g) :
    (∀ a ∈ C, IsLocalMinOn g C a → ∀ x ∈ C, g a ≤ g x) ∧
    Convex ℝ {x | x ∈ C ∧ ∀ y ∈ C, g x ≤ g y} := by
  refine ⟨fun _ ha h _ hx => (isMinOn_iff.mp
    (IsMinOn.of_isLocalMinOn_of_convexOn ha h hg)) _ hx, ?_⟩
  intro x hx y hy a b ha hb hab
  refine ⟨hg.1 hx.1 hy.1 ha hb hab, fun z hz => ?_⟩
  calc
    _ ≤ _ := hg.2 hx.1 hy.1 ha hb hab
    _ ≤ a * g z + b * g z := add_le_add (mul_le_mul_of_nonneg_left (hx.2 z hz) ha)
        (mul_le_mul_of_nonneg_left (hy.2 z hz) hb)
    _ = g z := by rw [← add_mul, hab, one_mul]

theorem m8 (hg : ConvexOn ℝ C g) {k : ℕ} (x : Fin k → E) (t : Fin k → ℝ)
    (hx : ∀ i, x i ∈ C) (ht : ∀ i, 0 ≤ t i) (hs : ∑ i, t i = 1) :
    g (∑ i, t i • x i) ≤ ∑ i, t i * g (x i) :=
  hg.map_sum_le (fun i _ => ht i) hs (fun i _ => hx i)

theorem m1 (f : ℝ → ℝ) (hf : Differentiable ℝ f) (a : ℝ)
    (h : ∀ x, deriv f x = 0 ↔ x = a) (hl : ∀ᶠ x in 𝓝[≠] a, f a < f x) :
    ∀ x, x ≠ a → f a < f x := by
  intro x hx
  by_contra! hle
  obtain ⟨z,hz,hm⟩ := isCompact_uIcc.exists_isMaxOn
    (show (uIcc a x).Nonempty from ⟨a,left_mem_uIcc⟩) hf.continuous.continuousOn
  have hw : ∃ w ∈ uIcc a x, f a < f w := by
    rcases hx.lt_or_gt with hlt | hgt
    · have hp : ∀ᶠ w in 𝓝[<] a, f a < f w := hl.filter_mono
        (nhdsWithin_mono _ (fun _ h' => ne_of_lt h'))
      obtain ⟨w,hw,hw',hw''⟩ := (hp.and (Eventually.and self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hlt)))).exists
      exact ⟨w, by rw [uIcc_of_ge hlt.le]; exact ⟨le_of_lt hw'', le_of_lt hw'⟩, hw⟩
    · have hp : ∀ᶠ w in 𝓝[>] a, f a < f w := hl.filter_mono
        (nhdsWithin_mono _ (fun _ h' => ne_of_gt h'))
      obtain ⟨w,hw,hw',hw''⟩ := (hp.and (Eventually.and self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hgt)))).exists
      exact ⟨w, by rw [uIcc_of_le hgt.le]; exact ⟨le_of_lt hw', le_of_lt hw''⟩, hw⟩
  obtain ⟨w,hw,hfw⟩ := hw
  have fa := hfw.trans_le (isMaxOn_iff.mp hm w hw)
  have fx := hle.trans_lt fa
  have hza : z ≠ a := fun e => fa.ne (congrArg f e.symm)
  have hzx : z ≠ x := fun e => fx.ne (congrArg f e.symm)
  apply hza
  apply (h z).mp
  apply IsLocalMax.deriv_eq_zero
  apply hm.isLocalMax
  exact Icc_mem_nhds (lt_of_le_of_ne hz.1 (by grind))
    (lt_of_le_of_ne hz.2 (by grind))

noncomputable def land (x y : ℝ) : ℝ := x^2 + y^2 * (1-x)^3

theorem m2 :
    (∀ x y : ℝ, deriv (fun t => land t y) x = 0 ∧ deriv (land x) y = 0 ↔
      x = 0 ∧ y = 0) ∧
    (∀ᶠ p : ℝ × ℝ in 𝓝[≠] (0,0), land 0 0 < land p.1 p.2) ∧
    land 5 1 = -39 ∧ ∀ y, land 2 y = 4 - y^2 := by
  refine ⟨?_, ?_, by norm_num [land], fun y => by unfold land; ring⟩
  · intro x y
    have dx : HasDerivAt (fun t => land t y) (2*x - 3*y^2*(1-x)^2) x := by
      convert! ((hasDerivAt_id' x).fun_pow 2).add
        ((((hasDerivAt_id' x).const_sub 1).fun_pow 3).const_mul (y^2)) using 1
      norm_num; ring
    have dy : HasDerivAt (land x) (2*y*(1-x)^3) y := by
      convert! ((((hasDerivAt_id' y).fun_pow 2).mul_const ((1-x)^3)).const_add (x^2)) using 1
      norm_num
    rw [dx.deriv, dy.deriv]
    constructor
    · rintro ⟨hx,hy⟩
      simp only [mul_eq_zero, pow_eq_zero_iff (by decide : 3 ≠ 0)] at hy
      rcases hy with (h|h)|h
      · norm_num at h
      · subst y; simpa using hx
      · rw [h] at hx
        norm_num at hx
        linarith
    · rintro ⟨rfl,rfl⟩; norm_num
  · rw [eventually_nhdsWithin_iff]
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
      (gt_mem_nhds (show ((0,0) : ℝ × ℝ).1 < 1 by norm_num))] with p hp
    change p.1 < 1 at hp
    intro h
    change p ≠ (0,0) at h
    have hpos : 0 < 1-p.1 := sub_pos.mpr hp
    simp only [land, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_add]
    by_cases hx : p.1 = 0
    · have hy : p.2 ≠ 0 := fun e => h (Prod.ext hx e)
      rw [hx]
      positivity
    · positivity

end Arche.Lessons.Astra.ClaimsDevAnaOptimisationConvexRoadAndLand1.Minima
