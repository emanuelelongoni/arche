import Arche.Lessons.FourierPointwise.Jump

/-! # One-sided data and the local limits for Fourier sums -/

noncomputable section
namespace Arche.Lessons.Astra.AnaFourierPointwiseCurves1.Shared

open Set Filter Topology _root_.MeasureTheory
open scoped Real
open Arche.Lessons.FourierPointwise Arche.Lessons.FourierPointwise.Shared

abbrev Fn := ℝ → ℂ

def Lip (f : Fn) (s : Set ℝ) (L : ℝ) :=
  ∀ x ∈ s, ∀ y ∈ s, ‖f x - f y‖ ≤ L * |x-y|

def Sides (f : Fn) (c δ L : ℝ) :=
  Lip f (Ioo (c-δ) c) L ∧ Lip f (Ioo c (c+δ)) L

def middle (l r : ℂ) := (l+r)/2
def saw (c x : ℝ) : ℂ := ↑(Gibbs.w (x-c))
def width (n : ℕ) := 2*(n:ℝ)+1

lemma width_pos (n : ℕ) : 0 < width n := by unfold width; positivity
lemma widens : Tendsto width atTop atTop :=
  tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))

lemma shrinks (u : ℝ) : Tendsto (fun n ↦ u / width n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop widens

def core (c δ η : ℝ) := Icc (c - δ + η) (c + δ - η)
def away (c δ η : ℝ) := {x : ℝ | η ≤ |x-c| ∧ |x-c| ≤ δ-η}

lemma core_iff {x c δ η : ℝ} : x ∈ core c δ η ↔ |x-c| ≤ δ-η := by
  simp only [core,mem_Icc,abs_le]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

lemma saw_sum (c : ℝ) :
    Per (saw c) ∧ ∀ n x, S (saw c) n x = (Gibbs.s n (x-c) : ℂ) := by
  obtain ⟨p,h⟩ := Jump.translate Gibbs.w_good c
  exact ⟨p,fun n x ↦ (h n x).trans (Gibbs.partialSum _ _)⟩

lemma Lip.sub {f : Fn} {s t : Set ℝ} {a : ℝ} (h : Lip f s a) (e : t ⊆ s) : Lip f t a :=
  fun x hx y hy ↦ h x (e hx) y (e hy)

lemma Lip.change {f g : Fn} {s : Set ℝ} {a : ℝ} (h : Lip f s a) (e : EqOn f g s) :
    Lip g s a := fun x hx y hy ↦ by rw [← e hx,← e hy]; exact h x hx y hy

lemma Lip.bigger {f : Fn} {s : Set ℝ} {a b : ℝ} (h : Lip f s a) (q : a ≤ b) : Lip f s b :=
  fun x hx y hy ↦ (h x hx y hy).trans (mul_le_mul_of_nonneg_right q (abs_nonneg _))

lemma Lip.cont {f : Fn} {a : ℝ} (h : Lip f univ a) : Continuous f :=
  (LipschitzWith.of_dist_le' fun x y ↦ by
    simpa only [dist_eq_norm,Real.norm_eq_abs] using h x trivial y trivial).continuous

lemma gentle {f : Fn} {a : ℝ} (p : Function.Periodic f 1) (h : Lip f univ a) :
    TendstoUniformly (S f) f atTop := by
  apply (Absolutely.absolutely p (L := a) (α := 1) (by norm_num) ?_).2
  exact fun x y ↦ by simpa only [Real.rpow_one] using h x trivial y trivial

/-- No prescribed value of f at any of the three endpoints. -/
lemma closedPiece {f : Fn} {a b L : ℝ} (ab : a < b) (p : 0 ≤ L)
    (h : Lip f (Ioo a b) L) :
    ∃ g, Lip g (Icc a b) L ∧ EqOn f g (Ioo a b) ∧
      Tendsto f (𝓝[>] a) (𝓝 (g a)) ∧ Tendsto f (𝓝[<] b) (𝓝 (g b)) := by
  have t : LipschitzOnWith L.toNNReal f (Ioo a b) :=
    LipschitzOnWith.of_dist_le' fun x hx y hy ↦ by
      simpa only [dist_eq_norm,Real.norm_eq_abs] using h x hx y hy
  -- The one-sided filters are Cauchy, and so are their images.
  have limits (x : ℝ) (hx : x ∈ closure (Ioo a b)) :
      ∃ y, Tendsto f (𝓝[Ioo a b] x) (𝓝 y) := by
    have := mem_closure_iff_nhdsWithin_neBot.mp hx
    have k : Cauchy (𝓝[Ioo a b] x) := cauchy_nhds.mono nhdsWithin_le_nhds
    exact cauchy_map_iff_exists_tendsto.mp
      (k.map_of_le t.uniformContinuousOn inf_le_right)
  let g := extendFrom (Ioo a b) f
  have e : EqOn f g (Ioo a b) :=
    fun x hx ↦ (extendFrom_extends t.continuousOn x hx).symm
  have v : LipschitzOnWith L.toNNReal g (Ioo a b) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [← e hx,← e hy]
    exact t.dist_le_mul x hx y hy
  have w := v.closure (continuousOn_extendFrom (Subset.refl _) limits)
  rw [closure_Ioo ab.ne] at w
  refine ⟨g,?_,e,?_,?_⟩
  · intro x hx y hy
    simpa only [dist_eq_norm,Real.norm_eq_abs, Real.coe_toNNReal _ p] using w.dist_le_mul x hx y hy
  · rw [← nhdsWithin_Ioo_eq_nhdsGT ab]
    exact tendsto_extendFrom (limits a (by rw [closure_Ioo ab.ne]; exact ⟨le_rfl,ab.le⟩))
  rw [← nhdsWithin_Ioo_eq_nhdsLT ab]
  exact tendsto_extendFrom (limits b (by rw [closure_Ioo ab.ne]; exact ⟨ab.le,le_rfl⟩))

end Arche.Lessons.Astra.AnaFourierPointwiseCurves1.Shared
