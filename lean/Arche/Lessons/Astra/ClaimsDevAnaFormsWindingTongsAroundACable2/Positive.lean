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
  rw [dite_eq_left (sub hy')]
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
    exact ite_eq_left hy
  · refine ((hg x h).add_const a).congr_of_eventuallyEq ?_
    filter_upwards [ht.mem_nhds h] with y hy
    by_cases k : y ∈ s
    · exact (ite_eq_left k).trans (ha (show y ∈ s ∩ t from ⟨k,hy⟩))
    exact ite_eq_right k

end

abbrev Space := ℂ × ℝ

def cut (d : ℝ) := {x : Space | x.1 ≠ 0 ∨ 0 < d * x.2}

lemma cut_open (d : ℝ) : IsOpen (cut d) :=
  (show IsOpen {x : Space | x.1 ≠ 0} from isOpen_ne_fun continuous_fst continuous_const).union
    (show IsOpen {x : Space | 0 < d * x.2} from isOpen_lt continuous_const (by fun_prop))

lemma covers (d : ℝ) (hd : d ≠ 0) (x : Space) (hx : x ∈ cut d) :
    ∃ t : Set Space, IsOpen t ∧ Convex ℝ t ∧ ((0:ℂ),d) ∈ t ∧ x ∈ t ∧ t ⊆ cut d := by
  have sep : ∃ L : ℂ →L[ℝ] ℝ, 0 < L x.1 + d*x.2 := by
    rcases hx with h|h
    · have aux (A : ℂ →L[ℝ] ℝ) (ha : A x.1 ≠ 0) :
          ∃ L : ℂ →L[ℝ] ℝ, 0 < L x.1 + d*x.2 := by
        refine ⟨((1-d*x.2)/A x.1) • A,?_⟩
        change 0 < (1-d*x.2)/A x.1 * A x.1 + d*x.2
        rw [div_mul_cancel₀ _ ha]
        linarith
      by_cases k : x.1.re = 0
      · apply aux Complex.imCLM
        intro he
        exact h (Complex.ext k he)
      exact aux Complex.reCLM k
    exact ⟨0, by simpa using h⟩
  obtain ⟨L,hl⟩ := sep
  let A : Space →L[ℝ] ℝ :=
    L.comp (ContinuousLinearMap.fst ℝ ℂ ℝ) + d • ContinuousLinearMap.snd ℝ ℂ ℝ
  refine ⟨{w | 0 < A w},isOpen_lt continuous_const A.continuous,
    convex_halfSpace_gt A.isLinear 0,?_,hl,?_⟩
  · simpa [A] using mul_self_pos.mpr hd
  · intro y hy
    change 0 < L y.1 + d*y.2 at hy
    by_cases h : y.1 = 0
    · exact Or.inr (by simpa [h] using hy)
    exact Or.inl h

lemma region : cut 1 ∪ cut (-1) = {z : Space | z ≠ 0} := by
  ext x
  change (x.1 ≠ 0 ∨ 0 < 1*x.2) ∨ (x.1 ≠ 0 ∨ 0 < -1*x.2) ↔ x ≠ 0
  constructor
  · rintro h rfl
    simp at h
  · intro h
    by_contra hn
    push Not at hn
    exact h (Prod.ext (by exact hn.1.1) (show x.2 = 0 by linarith [hn.1.2,hn.2.2]))

lemma overlap : IsPreconnected (cut 1 ∩ cut (-1)) := by
  have eq : cut 1 ∩ cut (-1) = ({0}ᶜ : Set ℂ) ×ˢ (univ : Set ℝ) := by
    ext x
    change (x.1 ≠ 0 ∨ 0 < 1*x.2) ∧ (x.1 ≠ 0 ∨ 0 < -1*x.2) ↔ x.1 ≠ 0 ∧ True
    constructor
    · rintro ⟨h,k⟩
      refine ⟨fun e => ?_,trivial⟩
      linarith [h.resolve_left (not_not.mpr e), k.resolve_left (not_not.mpr e)]
    · exact fun h => ⟨Or.inl h.1,Or.inl h.1⟩
  rw [eq]
  exact (isConnected_compl_singleton_of_one_lt_rank (by simp) (0 : ℂ)).isPreconnected.prod
    isPreconnected_univ

theorem positive : AllExact ℂ Set.univ ∧ AllExact (ℂ × ℝ) {z | z ≠ 0} := by
  constructor
  · intro W hw hd
    exact finish isOpen_univ W hw (convex_primitive isOpen_univ convex_univ W hw hd)
  · rw [← region]
    intro W hw hd
    refine finish ((cut_open 1).union (cut_open (-1))) W hw ?_
    obtain ⟨f,hf⟩ := patches _ (covers 1 one_ne_zero) W
      (fun z hz => hw z (Or.inl hz)) (fun z hz => hd z (Or.inl hz))
    obtain ⟨g,hg⟩ := patches _ (covers (-1) (by norm_num)) W
      (fun z hz => hw z (Or.inr hz)) (fun z hz => hd z (Or.inr hz))
    exact glue (cut_open _) (cut_open _) overlap hf hg

end Arche.Lessons.Astra.ClaimsDevAnaFormsWindingTongsAroundACable2.Positive
