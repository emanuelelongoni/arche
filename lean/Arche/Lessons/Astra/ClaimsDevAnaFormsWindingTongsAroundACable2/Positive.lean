import Mathlib

noncomputable section
open Set
open scoped ContDiff

namespace Arche.Lessons.Astra.ClaimsDevAnaFormsWindingTongsAroundACable2.Positive

def AllExact (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Set E) :=
  ∀ W : E → E →L[ℝ] ℝ, (∀ x ∈ s, ContDiffAt ℝ ∞ W x) →
    (∀ x ∈ s, ∀ u v, fderiv ℝ W x u v = fderiv ℝ W x v u) →
      ∃ f : E → ℝ, (∀ x ∈ s, ContDiffAt ℝ ∞ f x) ∧ ∀ x ∈ s, fderiv ℝ f x = W x

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W : E → E →L[ℝ] ℝ} {s t : Set E} {f g : E → ℝ}

def Primitive (W : E → E →L[ℝ] ℝ) (f : E → ℝ) (s : Set E) :=
  ∀ x ∈ s, HasFDerivAt f (W x) x

lemma Primitive.diff (h : Primitive W f s) : DifferentiableOn ℝ f s :=
  fun x hx => (h x hx).differentiableAt.differentiableWithinAt

lemma finish (hs : IsOpen s) (W : E → E →L[ℝ] ℝ)
    (hw : ∀ x ∈ s, ContDiffAt ℝ ∞ W x)
    (h : ∃ f, Primitive W f s) :
    ∃ f : E → ℝ, (∀ x ∈ s, ContDiffAt ℝ ∞ f x) ∧ ∀ x ∈ s, fderiv ℝ f x = W x := by
  obtain ⟨f,hf⟩ := h
  have he : EqOn (fderiv ℝ f) W s := fun x hx => (hf x hx).fderiv
  have sm : ContDiffOn ℝ ∞ W s := fun x hx => (hw x hx).contDiffWithinAt
  have hf' := (contDiffOn_infty_iff_fderiv_of_isOpen hs).mpr ⟨hf.diff,sm.congr he⟩
  exact ⟨f,fun x hx => hf'.contDiffAt (hs.mem_nhds hx),fun x hx => he hx⟩

lemma convex_primitive (hs : IsOpen s) (hc : Convex ℝ s) (W : E → E →L[ℝ] ℝ)
    (hw : ∀ x ∈ s, ContDiffAt ℝ ∞ W x)
    (hd : ∀ x ∈ s, ∀ u v, fderiv ℝ W x u v = fderiv ℝ W x v u) :
    ∃ f, Primitive W f s :=
  hc.exists_forall_hasFDerivAt_of_fderiv_symmetric hs
    (fun x hx => ((hw x hx).differentiableAt (by simp)).differentiableWithinAt) hd

/-- Normalize the primitives of convex patches to vanish at a common base point. -/
lemma patches (p : E) (cover : ∀ x ∈ s, ∃ t : Set E, IsOpen t ∧ Convex ℝ t ∧
    p ∈ t ∧ x ∈ t ∧ t ⊆ s)
    (W : E → E →L[ℝ] ℝ) (hw : ∀ x ∈ s, ContDiffAt ℝ ∞ W x)
    (hd : ∀ x ∈ s, ∀ u v, fderiv ℝ W x u v = fderiv ℝ W x v u) :
    ∃ f, Primitive W f s := by
  classical
  have data (x : s) : ∃ (t : Set E) (f : E → ℝ), IsOpen t ∧ Convex ℝ t ∧
      p ∈ t ∧ x.val ∈ t ∧ Primitive W f t ∧ f p = 0 := by
    obtain ⟨u,o,c,hp,hx,sub⟩ := cover x x.property
    obtain ⟨F,H⟩ := convex_primitive o c W (fun y hy => hw y (sub hy)) (fun y hy => hd y (sub hy))
    exact ⟨u,fun y => F y - F p,o,c,hp,hx,fun y hy => (H y hy).sub_const _,sub_self _⟩
  choose U F O C P X H Z using data
  let f (x : E) := if h : x ∈ s then F ⟨x,h⟩ x else 0
  refine ⟨f,fun x hx => ?_⟩
  let i : s := ⟨x,hx⟩
  refine (H i x (X i)).congr_of_eventuallyEq ?_
  obtain ⟨u,o,_,_,xu,sub⟩ := cover x hx
  filter_upwards [(O i).mem_nhds (X i), o.mem_nhds xu] with y hy hy'
  let j : s := ⟨y,sub hy'⟩
  have h1 : Primitive W (F j) (U j ∩ U i) := fun z hz => H j z hz.1
  have h2 : Primitive W (F i) (U j ∩ U i) := fun z hz => H i z hz.2
  have same := ((O j).inter (O i)).eqOn_of_fderiv_eq ((C j).inter (C i)).isPreconnected
    h1.diff h2.diff (fun z hz => (h1 z hz).fderiv.trans (h2 z hz).fderiv.symm)
    (show p ∈ U j ∩ U i from ⟨P j,P i⟩) ((Z j).trans (Z i).symm)
  dsimp only [f]
  rw [dif_pos (sub hy')]
  exact same (show y ∈ U j ∩ U i from ⟨X j,hy⟩)

lemma glue (hs : IsOpen s) (ht : IsOpen t) (hc : IsPreconnected (s ∩ t))
    (hf : Primitive W f s) (hg : Primitive W g t) :
    ∃ F, Primitive W F (s ∪ t) := by
  classical
  have h1 : Primitive W f (s ∩ t) := fun z hz => hf z hz.1
  have h2 : Primitive W g (s ∩ t) := fun z hz => hg z hz.2
  obtain ⟨a,ha⟩ := (hs.inter ht).exists_eq_add_of_fderiv_eq hc h1.diff h2.diff
    (fun z hz => (h1 z hz).fderiv.trans (h2 z hz).fderiv.symm)
  refine ⟨fun x => if x ∈ s then f x else g x + a,?_⟩
  rintro x (h|h)
  · refine (hf x h).congr_of_eventuallyEq ?_
    filter_upwards [hs.mem_nhds h] with y hy
    exact if_pos hy
  · refine ((hg x h).add_const a).congr_of_eventuallyEq ?_
    filter_upwards [ht.mem_nhds h] with y hy
    by_cases k : y ∈ s
    · exact (if_pos k).trans (ha (show y ∈ s ∩ t from ⟨k,hy⟩))
    exact ite_eq_right k

end

