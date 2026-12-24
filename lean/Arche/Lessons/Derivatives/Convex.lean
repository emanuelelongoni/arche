import Mathlib
open Set Filter Topology Real
namespace Arche.Lessons.Derivatives.Convex
def Chords (I : Set ℝ) (f : ℝ → ℝ) :=
  ∀ x ∈ I, ∀ y ∈ I, ∀ t ∈ Icc (0 : ℝ) 1,
    f ((1-t)*x+t*y) ≤ (1-t)*f x+t*f y

def Supports (I : Set ℝ) (f : ℝ → ℝ) :=
  ∀ x ∈ I, ∀ y ∈ I, f x + deriv f x * (y-x) ≤ f y

variable {I : Set ℝ} {f : ℝ → ℝ}

private lemma tangent (df : ∀ x ∈ I, DifferentiableAt ℝ f x)
    (h : Chords I f) : Supports I f := by
  intro x hx y hy
  let g := fun t : ℝ => x + t*(y-x)
  have dg : HasDerivAt g (y-x) 0 := by
    simpa [g] using! (((hasDerivAt_id' (0:ℝ)).mul_const (y-x)).const_add x)
  have D : HasDerivAt (f ∘ g) (deriv f x * (y-x)) 0 := by
    have H := (df x hx).hasDerivAt
    have H' : HasDerivAt f (deriv f x) (g 0) := by simpa [g] using H
    exact H'.comp 0 dg
  have bound : deriv f x * (y-x) ≤ f y - f x := by
    apply le_of_tendsto D.tendsto_slope_zero_right
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)]
      with t ht ht'
    have ht0 : 0 < t := ht
    have H := h x hx y hy t ⟨ht0.le,le_of_lt ht'⟩
    simp only [smul_eq_mul, Function.comp_apply, g, zero_add,zero_mul,add_zero,← div_eq_inv_mul]
    rw [div_le_iff₀ ht0,show x + t*(y-x) = (1-t)*x+t*y by ring]
    linarith
  linarith

private lemma increasing (h : Supports I f) : MonotoneOn (deriv f) I := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | lt
  · exact le_rfl
  have step : (deriv f x - deriv f y)*(y-x) ≤ 0 := by
    linarith [h x hx y hy,h y hy x hx]
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_left step (sub_pos.mpr lt))

private lemma below (hi : Convex ℝ I) (df : ∀ x ∈ I, DifferentiableAt ℝ f x)
    (h : MonotoneOn (deriv f) I) : Chords I f := by
  have mvt {u v : ℝ} (hu : u ∈ I) (hv : v ∈ I) (lt : u < v) :=
    exists_deriv_eq_slope f lt
      (fun t ht => (df t (hi.ordConnected.out hu hv ht)).continuousAt.continuousWithinAt)
      (fun t ht => (df t (hi.ordConnected.out hu hv (Ioo_subset_Icc_self ht))).differentiableWithinAt)
  have ordered (x : ℝ) (hx : x ∈ I) (y : ℝ) (hy : y ∈ I) (xy : x ≤ y)
      (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      f ((1-t)*x+t*y) ≤ (1-t)*f x+t*f y := by
    rcases xy.eq_or_lt with rfl | lt
    · simp [show (1-t)*x+t*x=x by ring]; linarith
    rcases ht.1.eq_or_lt with e | pos
    · simp [← e]
    rcases ht.2.eq_or_lt with e | small
    · simp [e]
    let z := (1-t)*x+t*y
    have xz : x < z := by dsimp [z]; nlinarith
    have zy : z < y := by dsimp [z]; nlinarith
    have hz := hi.ordConnected.out hx hy (show z ∈ Icc x y from ⟨xz.le,zy.le⟩)
    obtain ⟨u,hu,eu⟩ := mvt hx hz xz
    obtain ⟨v,hv,ev⟩ := mvt hz hy zy
    have H := h (hi.ordConnected.out hx hz (Ioo_subset_Icc_self hu))
      (hi.ordConnected.out hz hy (Ioo_subset_Icc_self hv)) (hu.2.trans hv.1).le
    rw [eu,ev,div_le_div_iff₀ (sub_pos.mpr xz) (sub_pos.mpr zy),
      show y-z=(1-t)*(y-x) by dsimp [z]; ring,
      show z-x=t*(y-x) by dsimp [z]; ring,← mul_assoc,← mul_assoc] at H
    change f z ≤ _
    linarith [(mul_le_mul_iff_left₀ (sub_pos.mpr lt)).mp H]
  intro x hx y hy t ht
  rcases le_total x y with xy | yx
  · exact ordered x hx y hy xy t ht
  simpa [add_comm] using ordered y hy x hx yx (1-t) ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩

/-- ana.deriv.convex.proof -/
theorem criteria (ho : IsOpen I) (hi : Convex ℝ I)
    (df : ∀ x ∈ I, DifferentiableAt ℝ f x) :
    (Chords I f ↔ Supports I f) ∧ (Supports I f ↔ MonotoneOn (deriv f) I) ∧
    ((∀ x ∈ I, DifferentiableAt ℝ (deriv f) x) →
      (MonotoneOn (deriv f) I ↔ ∀ x ∈ I, 0 ≤ deriv (deriv f) x)) := by
  refine ⟨⟨tangent df, fun h => below hi df (increasing h)⟩,
    ⟨increasing, fun h => tangent df (below hi df h)⟩, fun dd => ⟨?_,?_⟩⟩
  · intro h x hx
    rw [← derivWithin_of_mem_nhds (ho.mem_nhds hx)]
    exact h.derivWithin_nonneg
  intro h
  exact monotoneOn_of_deriv_nonneg hi (fun x hx => (dd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (dd x (interior_subset hx)).differentiableWithinAt)
    (fun x hx => h x (interior_subset hx))

