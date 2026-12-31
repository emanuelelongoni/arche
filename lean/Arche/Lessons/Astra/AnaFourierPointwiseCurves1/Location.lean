import Arche.Lessons.Astra.AnaFourierPointwiseCurves1.Peaks

/-! # Every maximizing and minimizing point approaches the jump -/

noncomputable section
namespace Arche.Lessons.Astra.AnaFourierPointwiseCurves1.Location

open Set Filter Topology _root_.MeasureTheory
open scoped Real
open Arche.Lessons.FourierPointwise Arche.Lessons.FourierPointwise.Shared Arche.Lessons.Astra.AnaFourierPointwiseCurves1.Shared Residual Peaks Gibbs

variable {f g : Fn} {c δ M η : ℝ} {l r : ℂ}

lemma small_saw {b : ℝ} (p : 0 < b) (q : b ≤ 1/2) :
    ∀ᶠ n in atTop, ∀ y, b ≤ |y| → |y| ≤ 1/2 →
      |s n y| ≤ 1/2 + (G-1/2)/4 := by
  have e : 0 < (G-1/2)/4 := by linarith [G_big]
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (Away.sawtail p q) _ e] with n hn y a u
  have z := hn y ⟨a,u⟩
  rw [dist_comm,Real.dist_eq] at z
  have b : |w y| ≤ 1/2 := by
    unfold w
    split
    · norm_num
    rw [abs_le]
    constructor <;> linarith [Int.fract_nonneg y,Int.fract_lt_one y]
  linarith [abs_sub_abs_le_abs_sub (s n y) (w y)]

def Extremum (f : Fn) (c η : ℝ) (n : ℕ) (x : ℝ) : Prop :=
  IsGreatest (values f n '' window c η) (values f n x) ∨
  IsLeast (values f n '' window c η) (values f n x)

lemma drift (d : Data f c δ l r g M) (p : 0 < δ) (j : 0 < (r-l).re) :
    ∃ η₀ ∈ Ioo (0:ℝ) δ, ∀ η ∈ Ioc (0:ℝ) η₀, ∀ ρ > 0, ∀ᶠ n in atTop,
      ∀ x ∈ window c η, Extremum f c η n x → |x-c| < ρ := by
  let e := (r-l).re * (G-1/2)/4
  have E : 0 < e := div_pos (mul_pos j (by linarith [G_big])) (by norm_num)
  obtain ⟨u,hu,H⟩ := local_control d p (show 0 < 2*e by positivity)
  obtain ⟨v,hv,K⟩ := extrema d p j E
  refine ⟨min u v,⟨lt_min hu.1 hv.1,(min_le_left u v).trans_lt hu.2⟩,?_⟩
  intro η h ρ r0
  have le := le_min_iff.mp h.2
  have small := (le.1.trans hu.2.le).trans d.small.le
  filter_upwards [H,K η ⟨h.1,le.2⟩,small_saw (lt_min r0 h.1)
    ((min_le_right _ _).trans small)] with n ctrl mx s0 x hx a
  obtain ⟨A,B,mx,mn,hA,hB⟩ := mx
  have y := window_iff.mp hx
  by_contra! L
  have z := abs_le.mp (s0 (x-c) ((min_le_left _ _).trans L) (y.trans small))
  have C := abs_le.mp (ctrl x (window_iff.mpr (y.trans le.1)))
  have a1 := mul_le_mul_of_nonneg_left z.1 j.le
  have a2 := mul_le_mul_of_nonneg_left z.2 j.le
  rcases a with t|t
  · rw [← t.unique mx,hi,abs_le] at hA
    unfold e at *
    linarith only [E,C.2,a2,hA.1]
  rw [← t.unique mn,lo,abs_le] at hB
  unfold e at *
  linarith only [E,C.1,a1,hB.2]

/-- On any fixed sufficiently small window the two extreme heights tend to
the stated limits, and every choice of an extremizing point tends to c. -/
def Fixed (f : Fn) (c δ : ℝ) (l r : ℂ) : Prop :=
  ∃ η₀ ∈ Ioo (0:ℝ) δ, ∀ η ∈ Ioc (0:ℝ) η₀, ∀ ε > 0, ∀ᶠ n in atTop,
    ∀ x ∈ window c η, Extremum f c η n x →
      |x-c| < ε ∧
      (IsGreatest (values f n '' window c η) (values f n x) → |values f n x - high l r| ≤ ε) ∧
      (IsLeast (values f n '' window c η) (values f n x) → |values f n x - low l r| ≤ ε)

theorem fixed (d : Data f c δ l r g M) (p : 0 < δ) (j : 0 < (r-l).re) :
    Fixed f c δ l r := by
  obtain ⟨η₀,h,v⟩ := drift d p j
  refine ⟨η₀,h,fun η e ε u ↦ ?_⟩
  obtain ⟨b,hb,r⟩ := extrema d p j u
  let w := min b η
  have hw : w ∈ Ioc 0 b := ⟨lt_min hb.1 e.1,min_le_left _ _⟩
  filter_upwards [v η e _ (lt_min u hw.1),r w hw] with n near away x hx t
  obtain ⟨A,B,a,b,c1,c2⟩ := away
  obtain ⟨i,k⟩ := lt_min_iff.mp (near x hx t)
  have he : x ∈ window c w := window_iff.mpr k.le
  have sub : values f n '' window c w ⊆ values f n '' window c η :=
    image_mono (fun _ hz ↦ window_iff.mpr ((window_iff.mp hz).trans (min_le_right _ _)))
  refine ⟨i,fun l ↦ ?_,fun l ↦ ?_⟩
  · have t : IsGreatest (values f n '' window c w) (values f n x) :=
      ⟨mem_image_of_mem _ he, fun _ y ↦ l.2 (sub y)⟩
    rwa [t.unique a]
  have t : IsLeast (values f n '' window c w) (values f n x) :=
    ⟨mem_image_of_mem _ he, fun _ y ↦ l.2 (sub y)⟩
  rwa [t.unique b]

end Arche.Lessons.Astra.AnaFourierPointwiseCurves1.Location
