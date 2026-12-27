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

def cubic (x y : ℝ) := y^2 - x^3 - x^2
def branch (x : ℝ) := √(x^3 + x^2)

private lemma left : ¬ ∃ g, Graph cubic (-1) 0 g := by
  rintro ⟨g, _, V, _, h⟩
  obtain ⟨x, ⟨hx, he⟩, hlt⟩ := ((h.filter_mono (nhdsWithin_le_nhds (s := Iio (-1)))).and
    self_mem_nhdsWithin).exists
  have hn : x < -1 := hlt
  have hm := (he _ hx).mpr rfl
  have hneg : x^2 * (x+1) < 0 := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (by linarith)) (by linarith)
  unfold cubic at hm
  nlinarith [sq_nonneg (g x)]

private lemma crossing : ¬ ∃ g, Graph cubic 0 0 g := by
  rintro ⟨g, _, V, hV, h⟩
  have hc : ContinuousAt branch 0 := by unfold branch; fun_prop
  have hz : branch 0 = 0 := by norm_num [branch]
  have hp : ∀ᶠ x in 𝓝 (0:ℝ), branch x ∈ V := hc.preimage_mem_nhds (by rwa [hz])
  have hn : ∀ᶠ x in 𝓝 (0:ℝ), -branch x ∈ V := hc.neg.preimage_mem_nhds (by simpa [hz])
  obtain ⟨x, ⟨⟨⟨_,he⟩,h1⟩,h2⟩,h3⟩ := ((((h.and hp).and hn).filter_mono
    (nhdsWithin_le_nhds (s := Ioi 0))).and self_mem_nhdsWithin).exists
  have hx : 0 < x := h3
  have hs : branch x ^ 2 = x^3 + x^2 := sq_sqrt (by positivity)
  have a := (he _ h1).mp (by unfold cubic; linarith)
  have b := (he _ h2).mp (by unfold cubic; nlinarith)
  have ht : 0 < branch x := by unfold branch; positivity
  linarith

theorem whichPointsAllow :
    cubic 0 0 = 0 ∧ cubic (-1) 0 = 0 ∧ cubic 3 6 = 0 ∧ cubic 3 (-6) = 0 ∧
    (¬ ∃ g, Graph cubic 0 0 g) ∧ (¬ ∃ g, Graph cubic (-1) 0 g) ∧
    Graph cubic 3 6 branch ∧ Graph cubic 3 (-6) (fun x => -branch x) := by
  have h6 : branch 3 = 6 := by
    unfold branch
    exact (sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  have hp : ∀ᶠ x in 𝓝 (3:ℝ), 0 < x := lt_mem_nhds (by norm_num)
  refine ⟨by norm_num [cubic], by norm_num [cubic], by norm_num [cubic], by norm_num [cubic],
    crossing,left, ⟨h6,Ioi 0,Ioi_mem_nhds (by norm_num),?_⟩,
    ⟨by simp [h6],Iio 0,Iio_mem_nhds (by norm_num),?_⟩⟩
  · filter_upwards [hp] with x hx
    have h : 0 < branch x := by unfold branch; positivity
    have hs : branch x ^ 2 = x^3 + x^2 := sq_sqrt (by positivity)
    refine ⟨h, fun y hy => ?_⟩
    rw [← sq_eq_sq₀ (show 0 < y from hy).le h.le, hs]
    unfold cubic
    constructor <;> intro e <;> linarith
  · filter_upwards [hp] with x hx
    have h : 0 < branch x := by unfold branch; positivity
    have hs : branch x ^ 2 = x^3 + x^2 := sq_sqrt (by positivity)
    refine ⟨neg_neg_of_pos h, fun y hy => ?_⟩
    rw [show y = -branch x ↔ -y = branch x by constructor <;> intro e <;> linarith, ← sq_eq_sq₀ (neg_nonneg.mpr (show y < 0 from hy).le) h.le, neg_sq, hs]
    unfold cubic
    constructor <;> intro e <;> linarith

end
end Arche.Lessons.Astra.ClaimsDevAnaContractImplicitFunctionLinesThatCross2.Plane
