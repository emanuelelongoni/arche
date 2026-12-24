import Mathlib
import Arche.Lessons.Singular.Link
import Arche.Lessons.Singular.Excision

/-! The links in a triangulated closed manifold (top.cohomology.duality-all-dimensions.proof,
Step 1). -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.Singular.Local
open Pairs Chains Space Theta Arche.Lessons.Singular.Simplicial Function
open Arche.Lessons.Singular.Excision (Eu space_pair)
open Arche.Lessons.Simplicial.Chains (Complex simplex E d word vtx basis)
variable {R : Type} [CommRing R] {V : Type} [Fintype V] [LinearOrder V]

/-- Each point has an open neighbourhood homeomorphic to `ℝⁿ`. -/
def Manifold (X : Type) [TopologicalSpace X] (n : ℕ) : Prop :=
  ∀ x : X, ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ Nonempty (O ≃ₜ Eu n)

/-- A homeomorphism of pairs gives isomorphisms. -/
lemma homeo_bij {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : X ≃ₜ Y) {A : Set X}
    {B : Set Y} (hf : Set.MapsTo (⟨f,f.continuous⟩ : C(X,Y)) A B)
    (hg : Set.MapsTo (⟨f.symm,f.symm.continuous⟩ : C(Y,X)) B A) (k : ℕ) :
    Bijective (mapRel R ⟨f,f.continuous⟩ hf k) := by
  refine bijective_iff_has_inverse.mpr ⟨mapRel R ⟨f.symm,f.symm.continuous⟩ hg k,
    fun x => ?_,fun x => ?_⟩
  · refine (Homotopy.mapRel_comp _ _ hg hf k x).trans ?_
    obtain ⟨z,hz,rfl⟩ := rep x
    refine Small.cls_congr _ _ ((congrArg (fun q => (push R q).f _ z) ?_).trans (push_id _ z))
    ext x; exact f.symm_apply_apply x
  · refine (Homotopy.mapRel_comp _ _ hf hg k x).trans ?_
    obtain ⟨z,hz,rfl⟩ := rep x
    refine Small.cls_congr _ _ ((congrArg (fun q => (push R q).f _ z) ?_).trans (push_id _ z))
    ext x; exact f.apply_symm_apply x

/-- The homology near a point: by excision it is that of `(ℝⁿ, ℝⁿ ∖ 0)`. -/
theorem near {X : Type} [TopologicalSpace X] [T1Space X] {n : ℕ} (h : Manifold X n) (b : X) :
    Nonempty (HRel R X {b}ᶜ n ≃ₗ[R] R) ∧ ∀ k, k ≠ n → Subsingleton (HRel R X {b}ᶜ k) := by
  obtain ⟨O,hO,hb,⟨e⟩⟩ := h b
  let f : O ≃ₜ Eu n := e.trans (Homeomorph.addRight (-(e ⟨b,hb⟩)))
  have f0 (x : O) : f x = 0 ↔ x.1 = b := by
    have : f x = e x + -(e ⟨b,hb⟩) := rfl
    rw [this,← sub_eq_add_neg,sub_eq_zero,e.injective.eq_iff,Subtype.ext_iff]
  have hZ : closure Oᶜ ⊆ interior ({b}ᶜ : Set X) := by
    rw [hO.isClosed_compl.closure_eq,isOpen_compl_singleton.interior_eq]
    exact fun x hx g => hx (Set.mem_singleton_iff.mp g ▸ hb)
  have E₁ (k) := Small.partC (R := R) hZ k
  rw [compl_compl] at E₁
  have E₂ (k) := homeo_bij (R := R) f (A := val O ⁻¹' {b}ᶜ) (B := {0}ᶜ)
    (fun x hx g => hx ((f0 x).mp g))
    (fun y hy g => hy (by have := (f0 (f.symm y)).mpr g; rwa [f.apply_symm_apply] at this)) k
  have i (k) : HRel R X {b}ᶜ k ≃ₗ[R] HRel R (Eu n) {0}ᶜ k :=
    (LinearEquiv.ofBijective _ (E₁ k)).symm.trans (LinearEquiv.ofBijective _ (E₂ k))
  obtain ⟨⟨g⟩,s⟩ := space_pair (R := R) n
  exact ⟨⟨(i n).trans g⟩,fun k hk => have := s k hk; (i k).injective.subsingleton⟩

/-- The link of `s`. -/
def lk (K : Complex V) (s : Finset V) : Complex V where
  faces := {t | (Disjoint s t ∧ s ∪ t ∈ K.faces) ∨ t = ∅}
  empty := .inr rfl
  down := by
    rintro t u (⟨a,b⟩|rfl) g
    · exact .inl ⟨Finset.disjoint_of_subset_right g a,K.down b (Finset.union_subset_union_right g)⟩
    · exact .inr (Finset.subset_empty.mp g)
lemma lk_iff {K : Complex V} {s : Finset V} (hs : s ∈ K.faces) (t : Finset V) :
    t ∈ (lk K s).faces ↔ Disjoint s t ∧ s ∪ t ∈ K.faces :=
  ⟨fun h => h.elim id (by rintro rfl; simpa using hs),.inl⟩

/-- The simplices that do not contain `s`. -/
def off (K : Complex V) {s : Finset V} (hs : s.Nonempty) : Complex V where
  faces := {t | t ∈ K.faces ∧ ¬ s ⊆ t}
  empty := ⟨K.empty,fun h => hs.ne_empty (Finset.subset_empty.mp h)⟩
  down := fun h g => ⟨K.down h.1 g,fun u => h.2 (Finset.Subset.trans u g)⟩

/-- Step 1: the reduced homology of the link of a simplex with `k + 1` vertices is that of a
sphere. The index `i` stands for the degree `i - 1`. -/
theorem link {K : Complex V} {n : ℕ} (h : Manifold (sp K) n) {s : Finset V} (hs : s ∈ K.faces)
    {k : ℕ} (hk : s.card = k+1) (i : ℕ) :
    (i+k = n → Nonempty (H (sc R (lk K s)) (none _) i ≃ₗ[R] R)) ∧
    (i+k ≠ n → Subsingleton (H (sc R (lk K s)) (none _) i)) := by
  have ne : s.Nonempty := Finset.card_pos.mp (by omega)
  have hb : mid ne ∈ sp K := by
    change supp (mid ne) ∈ K.faces; rwa [supp_mid]
  obtain ⟨e,_⟩ := Link.link_iso (R := R) (K := K) (L := lk K s) (T := off K ne) (fun t => Iff.rfl) (lk_iff hs) hk i
  let e₂ := LinearEquiv.ofBijective _ (partA (R := R) (K := K) (L := off K ne)
    (show (off K ne).faces ⊆ K.faces from fun _ h => h.1) (i+k+1))
  let e₃ := LinearEquiv.ofBijective _ (to_pun R ne (K := K) (L := off K ne) (fun t => Iff.rfl) (i+k+1))
  let e₄ := LinearEquiv.ofBijective _ (sub_bij (R := R) (S := sp K) (A := {⟨mid ne,hb⟩}ᶜ)
    (B := pun K ne) (fun x hx => ⟨x.2,fun g => hx (Subtype.ext (Set.mem_singleton_iff.mp g))⟩)
    (fun x hx => ⟨hx.1,fun g => hx.2 (Set.mem_singleton_iff.mpr (congrArg Subtype.val (Set.mem_singleton_iff.mp g)))⟩) (i+k+1))
  let f := ((e.trans e₂).trans e₃).trans e₄.symm
  obtain ⟨g,t⟩ := near (R := R) h ⟨mid ne,hb⟩
  constructor
  · rintro rfl; exact ⟨f.trans g.some⟩
  · intro hn; have := t _ hn; exact f.injective.subsingleton
end Arche.Lessons.Singular.Local
