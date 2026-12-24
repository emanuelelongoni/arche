import Mathlib
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix
namespace Arche.Lessons.VectorFields.Squares

/-- Points of space, by coordinates; lengths are taken with the dot product `⬝ᵥ`. -/
abbrev V := Fin 3 → ℝ
/-- Points of the parameter plane. -/
abbrev P := ℝ × ℝ

/-- The unit square `[0,1]²`. -/
def Q : Set P := Icc 0 1 ×ˢ Icc 0 1

/-- The four sides, run through counterclockwise. -/
def side (k : Fin 4) (u : ℝ) : P := ![(u,0),(1,u),(1-u,1),(0,1-u)] k

/-- A division of the set `I × {1,2,3,4}` of all sides into pairs. -/
structure Pairing (I : Type) where
  mate : I × Fin 4 → I × Fin 4
  twice : ∀ x, mate (mate x) = x
  other : ∀ x, mate x ≠ x

/-- Compatible families: paired sides are glued with opposite directions. -/
def Compatible {I E : Type} (σ : Pairing I) (f : I → P → E) : Prop :=
  ∀ i k, ∀ u ∈ Icc (0:ℝ) 1,
    f i (side k u) = f (σ.mate (i,k)).1 (side (σ.mate (i,k)).2 (1-u))

/-- `m` times continuously differentiable on open sets that contain the square. -/
def SmoothOn {I E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ) (f : I → P → E) : Prop :=
  ∀ i, ∃ U : Set P, IsOpen U ∧ Q ⊆ U ∧ ContDiffOn ℝ m (f i) U

/-- The partial derivatives. -/
def ds {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : P → E) (p : P) : E :=
  fderiv ℝ f p (1,0)
def dt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : P → E) (p : P) : E :=
  fderiv ℝ f p (0,1)

/-- The unit sphere. -/
def Sphere : Set V := {x | x ⬝ᵥ x = 1}

/-- The determinant of three vectors. -/
def det3 (a b c : V) : ℝ := (Matrix.of ![a,b,c]).det

lemma det3_eq (a b c : V) : det3 a b c =
    a 0*(b 1*c 2-b 2*c 1)+a 1*(b 2*c 0-b 0*c 2)+a 2*(b 0*c 1-b 1*c 0) := by
  simp [det3,Matrix.det_fin_three]; ring

/-- The number `det(f, ∂ₛf, ∂ₜf)`. -/
def J (f : P → V) (p : P) : ℝ := det3 (f p) (ds f p) (dt f p)

/-- A compatible family of twice continuously differentiable maps to the sphere. -/
structure Family {I : Type} (σ : Pairing I) (f : I → P → V) : Prop where
  compatible : Compatible σ f
  smooth : SmoothOn 2 f
  sphere : ∀ i, ∀ p ∈ Q, f i p ∈ Sphere

/-- All solutions of `f_i(s,t) = e` in the squares. -/
def Sol {I : Type} (f : I → P → V) (e : V) : Set (I × P) := {x | x.2 ∈ Q ∧ f x.1 x.2 = e}

/-- Regular points of the sphere. -/
def Regular {I : Type} (f : I → P → V) (e : V) : Prop :=
  e ∈ Sphere ∧ ∀ x ∈ Sol f e, x.2 ∈ interior Q ∧ J (f x.1) x.2 ≠ 0

/-- The sum of the signs of `w` over a (finite) set. -/
def count {α : Type} (S : Set α) (w : α → ℝ) : ℤ := ∑ᶠ x ∈ S, (SignType.sign (w x) : ℤ)

/-- The number `A(f)`. -/
def A {I : Type} [Fintype I] (f : I → P → V) : ℝ :=
  1/(4*Real.pi) * ∑ i, ∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..1, J (f i) (s,t)

/-- The torus: one square with opposite sides paired. -/
def torus : Pairing Unit where
  mate x := (x.1,x.2+2)
  twice := by decide
  other := by decide

lemma count_bij {α β : Type} {S : Set α} {T : Set β} {v : α → ℝ} {w : β → ℝ} (e : α → β)
    (h : BijOn e S T) (hs : ∀ x ∈ S, SignType.sign (v x) = SignType.sign (w (e x))) :
    count S v = count T w :=
  finsum_mem_eq_of_bijOn e h fun x hx => by rw [hs x hx]

lemma count_congr {α : Type} {S : Set α} {v w : α → ℝ}
    (hs : ∀ x ∈ S, SignType.sign (v x) = SignType.sign (w x)) : count S v = count S w :=
  count_bij id (bijOn_id S) hs

lemma count_neg {α : Type} (S : Set α) (w : α → ℝ) :
    count S (fun x => -w x) = -count S w := by
  simp only [count,Left.sign_neg,SignType.coe_neg]
  have h (x : α) : (∑ᶠ _ : x ∈ S, -(SignType.sign (w x) : ℤ)) =
      -∑ᶠ _ : x ∈ S, (SignType.sign (w x) : ℤ) := finsum_neg_distrib _
  simp only [h,finsum_neg_distrib]

lemma Q_eq : Q = Icc ((0,0) : P) (1,1) := Icc_prod_Icc ..
lemma Q_compact : IsCompact Q := isCompact_Icc.prod isCompact_Icc
lemma Q_interior : interior Q = Ioo 0 1 ×ˢ Ioo 0 1 := by
  rw [Q,interior_prod_eq,interior_Icc]
lemma Q_closure : closure (interior Q) = Q := by
  rw [Q_interior,closure_prod_eq,closure_Ioo (by norm_num),Q]
lemma Q_ae : (interior Q : Set P) =ᵐ[volume] Q := by
  rw [Q_interior,Q]
  exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc

lemma integral_Q {g : P → ℝ} (h : ContinuousOn g Q) :
    ∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..1, g (s,t) = ∫ p in Q, g p := by
  rw [Q,Measure.volume_eq_prod,setIntegral_prod _ (by
    rw [← Measure.volume_eq_prod]; exact h.integrableOn_compact Q_compact)]
  simp only [intervalIntegral.integral_of_le zero_le_one,integral_Icc_eq_integral_Ioc]

end Arche.Lessons.VectorFields.Squares
