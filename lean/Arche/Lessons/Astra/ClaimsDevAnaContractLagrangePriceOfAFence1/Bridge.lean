import Arche.Lessons.Contractions.Lagrange

open Set InnerProductSpace
open scoped Gradient RealInnerProductSpace
namespace Arche.Lessons.Astra.ClaimsDevAnaContractLagrangePriceOfAFence1.Bridge

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {g h : E → ℝ}

lemma normal (cg : ContDiff ℝ 1 g) {x y : E} (gx : g x = 0) (reg : fderiv ℝ g x ≠ 0)
    (best : ∀ u, g u = 0 → ‖x-y‖ ≤ ‖u-y‖) :
    ∃ t : ℝ, x-y = t • gradient g x := by
  let f : E → ℝ := fun u => ‖u-y‖^2
  have cf : ContDiff ℝ 1 f := (contDiff_id.sub (contDiff_const (c := y))).norm_sq (𝕜 := ℝ)
  have min : IsMinOn f {u ∈ univ | g u = 0} x := by
    intro u hu
    exact pow_le_pow_left₀ (norm_nonneg _) (best u hu.2) 2
  obtain ⟨t,ht⟩ := Arche.Lessons.Contractions.Lagrange.multiplier isOpen_univ
    (mem_univ x) cf.contDiffOn cg.contDiffOn gx reg (.inr min)
  have df := ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y).norm_sq.fderiv
  change fderiv ℝ f x = _ at df
  rw [df] at ht
  refine ⟨t/2,(toDual ℝ E).injective ?_⟩
  rw [map_smul, toDual_gradient]
  ext v
  have e := DFunLike.congr_fun ht v
  simp [two_smul] at e
  simp
  linarith

theorem certificate (cg : ContDiff ℝ 1 g) (ch : ContDiff ℝ 1 h)
    (kg : IsCompact {x | g x = 0}) (kh : IsCompact {y | h y = 0})
    (ng : {x | g x = 0}.Nonempty) (nh : {y | h y = 0}.Nonempty)
    (dis : Disjoint {x | g x = 0} {y | h y = 0})
    (rg : ∀ x, g x = 0 → fderiv ℝ g x ≠ 0)
    (rh : ∀ y, h y = 0 → fderiv ℝ h y ≠ 0) :
    (∃ x y, g x = 0 ∧ h y = 0 ∧ ∀ u v, g u = 0 → h v = 0 → ‖x-y‖ ≤ ‖u-v‖) ∧
    ∀ x y, g x = 0 → h y = 0 → (∀ u v, g u = 0 → h v = 0 → ‖x-y‖ ≤ ‖u-v‖) →
      x-y ≠ 0 ∧ (∃ t : ℝ, x-y = t • gradient g x) ∧ (∃ s : ℝ, x-y = s • gradient h y) := by
  constructor
  · obtain ⟨⟨x,y⟩,p,m⟩ := (kg.prod kh).exists_isMinOn (ng.prod nh)
      (f := fun z : E × E => ‖z.1 - z.2‖) (by fun_prop)
    exact ⟨x,y,p.1,p.2,fun u v hu hv => m (a := (u,v)) ⟨hu,hv⟩⟩
  · intro x y hx hy best
    refine ⟨sub_ne_zero.mpr (fun e => disjoint_left.mp dis hx (show h x = 0 by rwa [e])),
      normal cg hx (rg x hx) (fun u hu => best u y hu hy), ?_⟩
    obtain ⟨s,hs⟩ := normal ch (x := y) (y := x) hy (rh y hy)
      (fun v hv => by simpa only [norm_sub_rev y x,norm_sub_rev v x] using best x v hx hv)
    exact ⟨-s,by rw [neg_smul,← hs, neg_sub]⟩

end Arche.Lessons.Astra.ClaimsDevAnaContractLagrangePriceOfAFence1.Bridge
