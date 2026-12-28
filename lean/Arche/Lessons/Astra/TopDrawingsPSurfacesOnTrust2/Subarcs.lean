import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Windows
import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Curves
import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.RadialCells

/-! Dividing an embedded arc at marked points. A continuous injective parametrization of any unmarked portion between two marks gives exactly one such subarc. -/

noncomputable section
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Subarcs

open Set Metric Filter Topology
open scoped Classical Manifold ContDiff RealInnerProductSpace
open Function Arche.Lessons.Manifolds Arche.Lessons.Manifolds.ChartFields
open Curves Windows RadialCells Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000


lemma parametrize {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {s : Set X} {f : X → Y} (k : IsCompact s) (c : ContinuousOn f s) (i : InjOn f s) :
    ∃ e : s ≃ₜ f '' s, ∀ t, (e t).val = f t.val := by
  let g : s → f '' s := fun t => ⟨_,mem_image_of_mem f t.property⟩
  have b : Bijective g := by
    refine ⟨fun t u h => Subtype.ext (i t.2 u.2 (congrArg Subtype.val h)),?_⟩
    rintro ⟨_,t,h,rfl⟩
    exact ⟨⟨t,h⟩,rfl⟩
  have h : Continuous g := (continuousOn_iff_continuous_domRestrict.mp c).subtype_mk _
  have := isCompact_iff_compactSpace.mp k
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g b) h,fun _ => rfl⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]

def nodes (p : Curve M) (Z : Set M) := p.dom ∩ p.f ⁻¹' Z
abbrev Piece (p : Curve M) (Z : Set M) := Window (nodes p Z)
def arc (p : Curve M) {Z : Set M} (i : Piece p Z) : Curve M :=
  p.cut i.ab (Icc_subset_Icc i.left.1.1 i.right.1.2)

variable {Z : Set M} (p : Curve M)

lemma finite (fin : (p.trace ∩ Z).Finite) : (nodes p Z).Finite :=
  (fin.subset (show p.f '' nodes p Z ⊆ p.trace ∩ Z by
    rintro _ ⟨t,⟨h,g⟩,rfl⟩; exact ⟨p.image h,g⟩)).of_finite_image
    (p.inj.mono inter_subset_left)

lemma pieces (fin : (p.trace ∩ Z).Finite) : Finite (Piece p Z) := Window.finite (finite p fin)

lemma sub (i : Piece p Z) : (arc p i).dom ⊆ p.dom :=
  Icc_subset_Icc i.left.1.1 i.right.1.2

lemma trace (i : Piece p Z) : (arc p i).trace ⊆ p.trace := image_mono (sub p i)
lemma middle (i : Piece p Z) : (arc p i).core ⊆ p.core :=
  image_mono (Ioo_subset_Ioo i.left.1.1 i.right.1.2)

lemma tips (i : Piece p Z) : (arc p i).ends ⊆ Z := by
  rintro x (rfl|rfl)
  · exact i.left.2
  · exact i.right.2

lemma avoids (i : Piece p Z) {x} (hx : x ∈ (arc p i).core) : x ∉ Z := by
  obtain ⟨t,ht,rfl⟩ := hx
  exact fun e => i.clear t ht ⟨sub p i (Ioo_subset_Icc_self ht),e⟩

lemma cover (inc : p.ends ⊆ Z) (fin : (p.trace ∩ Z).Finite) {x} (hx : x ∈ p.trace) :
    ∃ i : Piece p Z, x ∈ (arc p i).trace := by
  obtain ⟨t,ht,rfl⟩ := hx
  obtain ⟨i,hi,_⟩ := Window.find (finite p fin)
    (show p.a ∈ nodes p Z from ⟨p.left,inc (mem_insert _ _)⟩)
    (show p.b ∈ nodes p Z from ⟨p.right,inc (.inr rfl)⟩) p.ab ht
  exact ⟨i,t,hi,rfl⟩

lemma union (inc : p.ends ⊆ Z) (fin : (p.trace ∩ Z).Finite) :
    p.trace = ⋃ i : Piece p Z, (arc p i).trace :=
  Subset.antisymm (fun _ hx => mem_iUnion.mpr (cover p inc fin hx))
    (iUnion_subset fun _ => trace p _)

lemma exclusive {i j : Piece p Z} {x} (h : x ∈ (arc p i).core) (k : x ∈ (arc p j).trace) :
    i = j := by
  obtain ⟨t,ht,rfl⟩ := h
  obtain ⟨s,hs,e⟩ := k
  have a : s = t := p.inj (sub p j hs) (sub p i (Ioo_subset_Icc_self ht)) e
  exact Window.equal i j ht (a ▸ hs)

variable [T2Space M]

lemma inverse : ∃ g : M → ℝ, ContinuousOn g p.trace ∧ LeftInvOn g p.f p.dom ∧
    RightInvOn g p.f p.trace ∧ MapsTo g p.trace p.dom := by
  obtain ⟨e,he⟩ := parametrize (s := p.dom) isCompact_Icc p.continuous p.inj
  let g := fun x => if h : x ∈ p.trace then (e.symm ⟨x,h⟩).val else 0
  have a (x) (hx : x ∈ p.trace) : g x = (e.symm ⟨x,hx⟩).val := dite_eq_left hx
  refine ⟨g,continuousOn_iff_continuous_domRestrict.mpr ?_,?_,?_,fun x hx => ?_⟩
  · exact (continuous_subtypeVal.comp e.symm.continuous).congr fun x => (a x x.2).symm
  · intro t ht
    rw [a _ (p.image ht)]
    have b : (⟨p.f t,p.image ht⟩ : p.trace) = e ⟨t,ht⟩ := Subtype.ext (he ⟨t,ht⟩).symm
    exact congrArg Subtype.val ((congrArg e.symm b).trans (e.symm_apply_apply _))
  · intro x hx
    rw [a _ hx,← he,e.apply_symm_apply]
  · rw [a x hx]; exact Subtype.property _

/-- Recognize a piece without choosing its direction or a particular
parameterization. This will apply to the graph sides of a strip. -/
theorem recognize {a b : ℝ} (lt : a < b) (f : ℝ → M)
    (c : ContinuousOn f (Icc a b)) (inj : InjOn f (Icc a b))
    (sub : MapsTo f (Icc a b) p.trace)
    (ha : f a ∈ Z) (hb : f b ∈ Z) (clear : ∀ t ∈ Ioo a b, f t ∉ Z) :
    ∃ i : Piece p Z, f '' Icc a b = (arc p i).trace := by
  obtain ⟨g,cg,_,inv,mg⟩ := inverse p
  let h := g ∘ f
  have ch : ContinuousOn h (Icc a b) := cg.comp c sub
  have mh : MapsTo h (Icc a b) p.dom := mg.comp sub
  have eq : EqOn (p.f ∘ h) f (Icc a b) := fun _ ht => inv (sub ht)
  have ih : InjOn h (Icc a b) := by
    intro x hx y hy e
    exact inj hx hy ((eq hx).symm.trans ((congrArg p.f e).trans (eq hy)))
  have l := left_mem_Icc.mpr lt.le
  have r := right_mem_Icc.mpr lt.le
  have ah : h a ∈ nodes p Z := ⟨mh l,show p.f (h a) ∈ Z by rw [show p.f (h a) = f a from eq l]; exact ha⟩
  have bh : h b ∈ nodes p Z := ⟨mh r,show p.f (h b) ∈ Z by rw [show p.f (h b) = f b from eq r]; exact hb⟩
  have empty : ∀ t ∈ h '' Ioo a b, t ∉ nodes p Z := by
    rintro _ ⟨t,ht,rfl⟩ m
    have e : p.f (h t) = f t := eq (Ioo_subset_Icc_self ht)
    exact clear t ht (e ▸ (show p.f (h t) ∈ Z from m.2))
  have im := image_congr eq
  rw [image_comp] at im
  rcases ch.strictMonoOn_of_injOn_Icc' lt.le ih with mono|anti
  · rw [ch.image_Ioo_of_strictMonoOn lt.le mono] at empty
    rw [ch.image_Icc_of_monotoneOn lt.le mono.monotoneOn] at im
    exact ⟨⟨_,_,ah,bh,mono l r lt,empty⟩,im.symm⟩
  · rw [ch.image_Ioo_of_strictAntiOn lt.le anti] at empty
    rw [ch.image_Icc_of_antitoneOn lt.le anti.antitoneOn] at im
    exact ⟨⟨_,_,bh,ah,anti l r lt,empty⟩,im.symm⟩

/-- A closed edge is the cone on its two endpoints. -/
theorem radial : Nonempty (Radial p.core) := by
  let f := fun t : ℝ => (t+1)/2
  have b : BijOn f (Disc ℝ) J := by
    refine ⟨fun t ht => ?_,fun x _ y _ e => ?_,fun t ht => ?_⟩
    · have h := abs_le.mp (mem_closedBall_zero_iff.mp ht)
      unfold f
      exact ⟨by linarith [h.1],by linarith [h.2]⟩
    · dsimp [f] at e; linarith
    · refine ⟨2*t-1,mem_closedBall_zero_iff.mpr ?_,by unfold f; ring⟩
      rw [Real.norm_eq_abs,abs_le]
      constructor <;> linarith [ht.1,ht.2]
  obtain ⟨e,he⟩ := parametrize (isCompact_closedBall (0:ℝ) 1)
    (p.unit_cont.comp (f := f) (by unfold f; fun_prop) b.mapsTo)
    (p.unit_inj.comp b.injOn b.mapsTo)
  have eq : (p.unit ∘ f) '' Disc ℝ = closure p.core := by
    rw [image_comp,b.image_eq,p.unit_image,p.closed]
  refine of_disc (e.trans (Homeomorph.setCongr eq)) ?_ (1:ℝ) (norm_one)
  intro x
  change (e x).val ∈ p.core ↔ _
  rw [he]
  change p.f (p.affine (f x.val)) ∈ p.core ↔ _
  rw [p.core_iff (p.bij.mapsTo (b.mapsTo x.2)),Real.norm_eq_abs,abs_lt]
  have pos := sub_pos.mpr p.ab
  simp only [Curve.affine,mem_Ioo,f]
  constructor
  · intro h
    constructor
    · by_contra! h'; nlinarith [h.1]
    · by_contra! h'; nlinarith [h.2]
  · intro h
    constructor <;> nlinarith [h.1,h.2]

end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Subarcs
