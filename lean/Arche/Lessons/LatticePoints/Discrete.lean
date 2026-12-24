import Mathlib
open MeasureTheory MeasureTheory.Measure Module Matrix Set Filter
open scoped ENNReal Pointwise Topology
noncomputable section
namespace Arche.Lessons.LatticePoints.Discrete

open Submodule Bornology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def LocFin (L : Submodule ℤ E) :=
  ∀ S : Set E, IsBounded S → (S ∩ (L : Set E)).Finite

-- Work inside the real span. The zero space is allowed.
omit [FiniteDimensional ℝ E] in
lemma indexBound (L : Submodule ℤ E) (hf : LocFin L)
    {I : Type} [Fintype I] (b : Basis I ℝ E)
    (hb : span ℤ (range b) ≤ L) :
    ∃ m : ℕ, 0 < m ∧ ∀ x ∈ L, m • x ∈ span ℤ (range b) := by
  classical
  let D := span ℤ (range b)
  let G := L.map D.mkQ
  have fin : (G : Set (E ⧸ D)).Finite := by
    refine Set.Finite.of_finite_image
      (f := ((↑) : _ → E) ∘ ZSpan.quotientEquiv b) ?_
      (Subtype.coe_injective.comp (ZSpan.quotientEquiv b).injective).injOn
    apply (hf _ (ZSpan.fundamentalDomain_isBounded b)).subset
    rintro _ ⟨_, ⟨x,hx,rfl⟩, rfl⟩
    rw [Function.comp_apply, mkQ_apply, ZSpan.quotientEquiv_apply_mk,
      ZSpan.fractRestrict_apply]
    exact ⟨ZSpan.fract_mem_fundamentalDomain b x, L.sub_mem hx (hb (ZSpan.floor b x).property)⟩
  let := fin.fintype
  refine ⟨Fintype.card G, Fintype.card_pos, fun x hx => ?_⟩
  let y : G := ⟨D.mkQ x, x, hx, rfl⟩
  have kill : Fintype.card G • y = 0 := card_nsmul_eq_zero
  apply (Quotient.mk_eq_zero D).mp
  rw [Quotient.mk_smul]
  exact congrArg Subtype.val kill

lemma full (L : Submodule ℤ E) (hf : LocFin L)
    (ht : span ℝ (L : Set E) = ⊤) :
    ∃ r : ℕ, ∃ v : Fin r → E, LinearIndependent ℝ v ∧ span ℤ (range v) = L := by
  classical
  obtain ⟨s,hs,eq,li⟩ := exists_linearIndependent ℝ (L : Set E)
  let b := Basis.mk li (by
    rw [← ht, ← eq]
    exact span_mono (by simp))
  let : Fintype s := li.setFinite.fintype
  have inc : span ℤ (range b) ≤ L := by
    apply span_le.mpr
    simpa [b, Basis.coe_mk] using hs
  obtain ⟨m,hm,kill⟩ := indexBound L hf b inc
  have nz : (m : ℝ) ≠ 0 := by positivity
  let e := LinearEquiv.smulOfNeZero ℝ E (m : ℝ)⁻¹ (inv_ne_zero nz)
  let d := b.map e
  have sub : L ≤ span ℤ (range d) := by
    intro x hx
    have mem : e (m • x) ∈ (span ℤ (range b)).map (e.toLinearMap.restrictScalars ℤ) :=
      ⟨_, kill x hx, rfl⟩
    rw [map_span, ← Set.range_comp] at mem
    have ex : e (m • x) = x := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, LinearEquiv.smulOfNeZero_apply, inv_smul_smul₀ nz]
    rw [ex] at mem
    exact mem
  let w := d.restrictScalars ℤ
  obtain ⟨r,u⟩ := basisOfPidOfLE sub w
  let v := L.subtype ∘ u
  have gen : span ℤ (range v) = L := by
    rw [show v = L.subtype ∘ u from rfl, Set.range_comp, ← map_span, u.span_eq,
      map_subtype_top]
  have spans : span ℝ (range v) = ⊤ := by
    rw [← span_span_of_tower ℤ, gen, ht]
  have rank : Fintype.card (Fin r) ≤ finrank ℝ E := by
    let := Module.Finite.of_basis w
    have le := Submodule.finrank_mono sub
    rw [finrank_eq_card_basis u, finrank_eq_card_basis w] at le
    rw [finrank_eq_card_basis b]
    exact le
  exact ⟨r,v,linearIndependent_of_top_le_span_of_card_le_finrank spans.ge rank, gen⟩

lemma coords {I : Type} [Fintype I] (b : Basis I ℝ E) :
    LocFin (span ℤ (range b)) := by
  classical
  intro S hs
  have cp := hs.isCompact_closure
  have bounds (i : I) : ∃ a c : ℤ, ∀ x ∈ S, ⌊b.repr x i⌋ ∈ Icc a c := by
    have ct := (b.coord i).continuous_of_finiteDimensional.continuousOn (s := closure S)
    obtain ⟨a,ha⟩ := cp.bddBelow_image ct
    obtain ⟨c,hc⟩ := cp.bddAbove_image ct
    exact ⟨⌊a⌋,⌊c⌋,fun x hx =>
      ⟨Int.floor_mono (ha (mem_image_of_mem _ (subset_closure hx))),
       Int.floor_mono (hc (mem_image_of_mem _ (subset_closure hx)))⟩⟩
  choose a c bound using bounds
  apply (Set.Finite.pi (fun i => finite_Icc (a i) (c i)) |>.image
    (fun z : I → ℤ => ∑ i, z i • b i)).subset
  intro x hx
  refine ⟨fun i => ⌊b.repr x i⌋, fun i _ => bound i x hx.1, ?_⟩
  simpa only [ZSpan.floor, Submodule.coe_sum, Submodule.coe_smul_of_tower,
    Basis.restrictScalars_apply] using ZSpan.floor_eq_self_of_mem b x hx.2

/-- geo.lattice.discrete.proof. Finite intersections with bounded sets
are equivalent to an integer span of real-linearly independent vectors. -/
theorem cert (L : Submodule ℤ E) : LocFin L ↔
    ∃ r : ℕ, ∃ v : Fin r → E, LinearIndependent ℝ v ∧ span ℤ (range v) = L := by
  classical
  constructor
  · intro hf
    let W := span ℝ (L : Set E)
    let f := W.subtype
    let D := L.comap (f.restrictScalars ℤ)
    have img : D.map (f.restrictScalars ℤ) = L :=
      map_comap_eq_self fun x hx => ⟨⟨x,subset_span hx⟩,rfl⟩
    have im : f '' (D : Set W) = (L : Set E) := congrArg SetLike.coe img
    have top : span ℝ (D : Set W) = ⊤ := by
      apply map_injective_of_injective (injective_subtype W)
      rw [map_span, im, Submodule.map_top, range_subtype]
    have fin : LocFin D := by
      intro S hs
      apply Set.Finite.of_finite_image (f := f) _ (injective_subtype W).injOn
      apply (hf _ (hs.isCompact_closure.image f.continuous_of_finiteDimensional).isBounded).subset
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨mem_image_of_mem _ (subset_closure hx.1),hx.2⟩
    obtain ⟨r,v,li,gen⟩ := full D fin top
    refine ⟨r,f ∘ v,li.map' f (ker_subtype _),?_⟩
    rw [← gen, map_span] at img
    rw [Set.range_comp]
    exact img
  · rintro ⟨r,v,li,rfl⟩
    have hi : LinearIndepOn ℝ id (range v) := li.linearIndepOn_id
    let b := Basis.extend hi
    have inc : range v ⊆ range b := by
      intro x hx
      exact ⟨⟨x,hi.subset_extend (subset_univ _) hx⟩,Basis.extend_apply_self _ _⟩
    let := Fintype.ofFinite (hi.extend (subset_univ _))
    exact fun S hs => (coords b S hs).subset
      (inter_subset_inter_right _ (SetLike.coe_subset_coe.mpr (span_mono inc)))
end Arche.Lessons.LatticePoints.Discrete
