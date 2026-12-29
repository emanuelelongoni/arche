import Arche.Lessons.Astra.AnaPiecesComputation1.Geometry

namespace Arche.Lessons.Astra.AnaPiecesComputation1.Energy

open MeasureTheory Set Filter Arche.Lessons.Astra.AnaPiecesComputation1.Shared
  Arche.Lessons.Astra.AnaPiecesComputation1.Geometry Arche.Lessons.GeoPlane.Shared
open scoped RealInnerProductSpace
noncomputable section

variable {h σ : ℝ} {Ω : Set P} {ι : Type} [Fintype ι]

def Weak (Ω : Set P) (f : P → ℝ) (g : P → P) :=
  ∀ v k, Rep Ω v k → (∫ x in Ω, inner ℝ (g x) (k x)) = ∫ x in Ω, f x * v x

def Gal (M : Mesh ι Ω h σ) (f v : P → ℝ) :=
  V M v ∧ ∀ w, V M w → (∫ x in Ω, inner ℝ (gradient v x) (gradient w x)) = ∫ x in Ω, f x * w x


variable {u v w f : P → ℝ} {g k : P → P} {G K : G2 Ω}

lemma pairing (hg : ⇑G =ᵐ[volume.restrict Ω] g) (hk : ⇑K =ᵐ[volume.restrict Ω] k) :
    (∫ x in Ω, ⟪g x,k x⟫) = ⟪G,K⟫ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hg,hk] with x hx hy using by rw [hx,hy]

lemma diff_eq (hg : ⇑G =ᵐ[volume.restrict Ω] g) (hk : ⇑K =ᵐ[volume.restrict Ω] k) :
    ⇑(G-K) =ᵐ[volume.restrict Ω] g-k := by
  filter_upwards [Lp.coeFn_sub G K,hg,hk] with x he hx hy
  simp only [he, Pi.sub_apply,hx,hy]

lemma norm_sq (hg : ⇑G =ᵐ[volume.restrict Ω] g) (hk : ⇑K =ᵐ[volume.restrict Ω] k) :
    (∫ x in Ω, ‖g x - k x‖ ^ 2) = ‖G - K‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq]
  exact pairing (diff_eq hg hk) (diff_eq hg hk)

variable (M : Mesh ι Ω h σ)

lemma orthog (he : Weak Ω f g) (hv : Gal M f v) (hw : V M w)
    {W : G2 Ω} (hg : ⇑G =ᵐ[volume.restrict Ω] g)
    (hx : ⇑K =ᵐ[volume.restrict Ω] gradient v)
    (hy : ⇑W =ᵐ[volume.restrict Ω] gradient w) :
    ⟪G-K,W⟫ = 0 := by
  rw [inner_sub_left, ← pairing hg hy, ← pairing hx hy,
    he w _ (conform M hw),hv.2 w hw,sub_self]

/-- Pythagoras in the gradient space. -/
lemma best (hu : Rep Ω u g) (he : Weak Ω f g) (hv : Gal M f v) (hw : V M w) :
    (∫ x in Ω, ‖g x - gradient v x‖^2) ≤ ∫ x in Ω, ‖g x - gradient w x‖^2 := by
  obtain ⟨U,_,_,hg⟩ := hu
  obtain ⟨X,_,_,hx⟩ := conform M hv.1
  obtain ⟨Y,_,_,hy⟩ := conform M hw
  rw [norm_sq hg hx,norm_sq hg hy,show U.2-Y.2 = (U.2-X.2)+(X.2-Y.2) by abel,
    norm_add_sq_real,inner_sub_right,orthog M he hv hv.1 hg hx hx,
    orthog M he hv hw hg hx hy,sub_self,mul_zero,add_zero]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Test the dual equation on the primal error, subtract a conforming
approximation by orthogonality, and apply Cauchy–Schwarz in L². -/
lemma dual (hu : Rep Ω u g) (he : Weak Ω f g) (hv : Gal M f v) (hw : V M w)
    (hz : Weak Ω (u-v) k) (hk : MemLp k 2 (volume.restrict Ω)) :
    (∫ x in Ω, (u x - v x)^2) ≤ Real.sqrt (∫ x in Ω, ‖g x - gradient v x‖^2) *
      Real.sqrt (∫ x in Ω, ‖k x - gradient w x‖^2) := by
  obtain ⟨U,hU,hu',hg⟩ := hu
  obtain ⟨X,hX,hv',hx⟩ := conform M hv.1
  obtain ⟨Y,_,_,hy⟩ := conform M hw
  have err : Rep Ω (u-v) (g-gradient v) := by
    refine ⟨U-X,(H Ω).sub_mem hU hX,?_,diff_eq hg hx⟩
    filter_upwards [Lp.coeFn_sub U.1 X.1,hu',hv'] with x he hx hy
    change (U.1-X.1) x = _
    simp only [he,Pi.sub_apply,hx,hy]
  have e := hz (u-v) _ err
  rw [pairing hk.coeFn_toLp (diff_eq hg hx),real_inner_comm] at e
  simp only [Pi.sub_apply, ← sq] at e
  rw [← e,norm_sq hg hx,norm_sq hk.coeFn_toLp hy,
    Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  have t := (le_abs_self _).trans (abs_real_inner_le_norm (U.2-X.2) (hk.toLp k-Y.2))
  rw [inner_sub_right,orthog M he hv hw hg hx hy,sub_zero] at t
  exact t

end
end Arche.Lessons.Astra.AnaPiecesComputation1.Energy
