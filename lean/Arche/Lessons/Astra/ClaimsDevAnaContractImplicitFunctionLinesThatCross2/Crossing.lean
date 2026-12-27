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

