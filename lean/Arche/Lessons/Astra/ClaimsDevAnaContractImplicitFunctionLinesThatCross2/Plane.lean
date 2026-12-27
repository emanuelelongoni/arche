import Mathlib
open Set Filter Real
open scoped Topology

namespace Arche.Lessons.Astra.ClaimsDevAnaContractImplicitFunctionLinesThatCross2.Plane
noncomputable section

def Graph (F : ℝ → ℝ → ℝ) (a b : ℝ) (g : ℝ → ℝ) :=
  g a = b ∧ ∃ V ∈ 𝓝 b, ∀ᶠ x in 𝓝 a,
    g x ∈ V ∧ ∀ y ∈ V, F x y = 0 ↔ y = g x

def ellipse (x y : ℝ) := x^2 + x*y + y^2 - 3
def upper (x : ℝ) := (√(12 - 3*x^2) - x)/2

private lemma localUpper {a b : ℝ} (ha : a^2 = 1) (hb : b = (3-a)/2) :
    Graph ellipse a b upper ∧ HasDerivAt upper ((-a-1)/2) a := by
  have hs : √(12 - 3*a^2) = 3 := by rw [ha]; norm_num
  have hv : upper a = b := by rw [upper, hs, hb]
  have hd : HasDerivAt upper ((-a-1)/2) a := by
    have ht : HasDerivAt (fun x : ℝ => 12 - 3*x^2) (-6*a) a := by
      convert (((hasDerivAt_id' a).pow 2).const_mul 3).const_sub 12 using 1
      ring
    convert ((ht.sqrt (by dsimp; rw [ha]; norm_num)).sub (hasDerivAt_id' a)).div_const 2 using 1
    · rfl
    rw [hs]
    ring
  have hp : b > 3/4 := by nlinarith [sq_nonneg (a-1)]
  have hh := hd.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (show 3/4 < upper a by rwa [hv]))
  refine ⟨⟨hv, Ioi (3/4), Ioi_mem_nhds hp, ?_⟩, hd⟩
  filter_upwards [hh, lt_mem_nhds (show -(3/2:ℝ) < a by nlinarith [sq_nonneg (a+1)]),
    gt_mem_nhds (show a < 2 by nlinarith [sq_nonneg (a-1)])] with x hx hx' hx''
  refine ⟨hx, fun y hy => ?_⟩
  have hn : 0 ≤ 12 - 3*x^2 := by nlinarith
  have hy' : 3/4 < y := hy
  unfold upper ellipse
  constructor
  · intro he
    have hroot : √(12 - 3*x^2) = x + 2*y :=
      (sqrt_eq_iff_eq_sq hn (by linarith)).mpr (by nlinarith)
    linarith
  · rintro rfl
    nlinarith [sq_sqrt hn]

theorem tiltedEllipse :
    (Graph ellipse 1 1 upper ∧ HasDerivAt upper (-1) 1) ∧
    (Graph ellipse (-1) 2 upper ∧ HasDerivAt upper 0 (-1)) ∧
    ellipse 2 (-1) = 0 ∧ ∀ x y, ellipse x y = 0 → x ≤ 2 := by
  refine ⟨?_, ?_, by norm_num [ellipse], ?_⟩
  · convert localUpper (a := 1) (b := 1) (by norm_num) (by norm_num) using 2
    norm_num
  · convert localUpper (a := -1) (b := 2) (by norm_num) (by norm_num) using 2
    norm_num
  · unfold ellipse
    intro x y h
    nlinarith [sq_nonneg (x + 2*y), sq_nonneg (x-2)]
