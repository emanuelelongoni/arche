import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.LinksLocal
import Arche.Lessons.Simplicial.Euler
import Arche.Lessons.Simplicial.Components

noncomputable section
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.LinksRanks
open LinksLocal
open Arche.Lessons.Singular.Pairs Arche.Lessons.Singular.Theta Arche.Lessons.Singular.Space
open Arche.Lessons.Simplicial.Chains (Complex Face)
open Arche.Lessons.Simplicial.Components Module
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] [LinearOrder V] {K : Complex V} {s : Finset V}

/-- In indices ≥ 2 the ordinary and reduced complexes yield exactly the same groups. -/
lemma compare (R : Type) [Field R] (L : Complex V) (b : Bool) (k : ℕ) :
    Nonempty (Arche.Lessons.Simplicial.Chains.H R L b (k+2) ≃ₗ[R] Red R L (k+2)) := by
  have hB : Arche.Lessons.Simplicial.Chains.B R L b (k+2) = B (sc R L) (none _) (k+2) := by
    rw [B, show (none (Amb R V)).S (k+2) = ⊥ from rfl, sup_bot_eq]
    unfold Arche.Lessons.Simplicial.Chains.B
    rw [Arche.Lessons.Simplicial.Chains.diff,ite_eq_left (Or.inr (by omega))]
    rfl
  have hZ : Arche.Lessons.Simplicial.Chains.Z R L b (k+2) = Z (sc R L) (none _) (k+2) := by
    ext x
    refine and_congr_right fun _ => ?_
    change Arche.Lessons.Simplicial.Chains.diff R b (k+2) x = 0 ↔
      Arche.Lessons.Simplicial.Chains.d R x ∈ (⊥ : Submodule R (Arche.Lessons.Simplicial.Chains.E R V))
    rw [Arche.Lessons.Simplicial.Chains.diff,ite_eq_left (Or.inr (by omega)),Submodule.mem_bot]
  have gen : ∀ (Z₁ Z₂ B₁ B₂ : Submodule R (Arche.Lessons.Simplicial.Chains.E R V)), Z₁ = Z₂ → B₁ = B₂ →
      Nonempty ((Z₁ ⧸ B₁.comap Z₁.subtype) ≃ₗ[R] (Z₂ ⧸ B₂.comap Z₂.subtype)) := by
    rintro _ _ _ _ rfl rfl
    exact ⟨LinearEquiv.refl _ _⟩
  exact gen _ _ _ _ hZ hB

lemma maximal (h : Plane (sp K)) (t : Top K s) : s.card = 3 := by
  have eq : border t.mem t.ne = Arche.Lessons.Simplicial.Cone.shell s t.ne := by
    have extc (A B : Complex V) (e : A.faces = B.faces) : A = B := by
      cases A; cases B; congr
    apply extc
    ext u
    change (s ∪ u ∈ K.faces ∧ ¬ s ⊆ u) ↔ u ⊂ s
    exact and_congr_left fun _ => ⟨fun a => Finset.union_eq_left.mp
      (t.max _ a Finset.subset_union_left), fun a => by rw [Finset.union_eq_left.mpr a]; exact t.mem⟩
  by_contra hn
  have iso := (circle ℚ h t.mem t.ne).1.some
  rw [eq] at iso
  let _ := Arche.Lessons.Simplicial.Cone.offTop ℚ s t.ne (k := 2) (Ne.symm hn)
  have ss := ((compare ℚ (Arche.Lessons.Simplicial.Cone.shell s t.ne) true 0).some.trans iso).surjective.subsingleton
  exact zero_ne_one (ss.elim _ _)

theorem step3 (h : Plane (sp K)) (hs : s ∈ K.faces) (hn : s.Nonempty) :
    ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3 := by
  obtain ⟨t,⟨ht,hst⟩,hm⟩ := Set.exists_max_image {t | t ∈ K.faces ∧ s ⊆ t}
    Finset.card (Set.toFinite _) ⟨s,hs,Finset.Subset.refl _⟩
  exact ⟨t,ht,hst,maximal h ⟨hn.mono hst,ht,fun u hu g =>
    (Finset.eq_of_subset_of_card_le g (hm u ⟨hu,hst.trans g⟩)).symm⟩⟩

lemma bound (h : Plane (sp K)) (hs : s ∈ K.faces) : s.card ≤ 3 := by
  rcases s.eq_empty_or_nonempty with rfl|hn
  · simp
  obtain ⟨t,_,g,e⟩ := step3 h hs hn
  exact (Finset.card_le_card g).trans_eq e

lemma empty_rank (R : Type) [Field R] :
    Nonempty (Red R (Arche.Lessons.Singular.Simplicial.pt V) 0 ≃ₗ[R] R) := by
  let P := Arche.Lessons.Singular.Simplicial.pt V
  have e := LinearEquiv.ofBijective _ (Arche.Lessons.Singular.Simplicial.step₂ (R := R) P 0)
  have d := LinearEquiv.ofBijective _ (Arche.Lessons.Singular.Chains.sub_bij_red (R := R) (sp P) 0)
  let _ : IsEmpty (sp P) := ⟨fun x => (supp_ne x.val).ne_empty x.property⟩
  exact ⟨(e.trans d.symm).trans (Arche.Lessons.Singular.Excision.empty_sphere (X := sp P) (R := R)).1.some⟩

lemma rank_zero (h : Plane (sp K)) (hs : s ∈ K.faces) (hn : s.Nonempty) :
    finrank ℚ (Arche.Lessons.Simplicial.Chains.H ℚ (border hs hn) false 1) = 1 := by
  let L := border hs hn
  have a := (circle ℚ h hs hn).2
  have e := LinearEquiv.ofBijective _ (shift ℚ (sc_mono (Arche.Lessons.Singular.Simplicial.pt_le L)) 0
    (a 0 (by decide)) (a 1 (by decide)))
  have d := (Arche.Lessons.Singular.Simplicial.ordinary (R := ℚ) L 0).choose
  exact ((d.trans e).trans (empty_rank ℚ).some).finrank_eq.trans (finrank_self _)

lemma connected (h : Plane (sp K)) (hs : s ∈ K.faces) (hn : s.Nonempty) :
    Subsingleton (Parts (edge (border hs hn))) ∧ Nonempty (Parts (edge (border hs hn))) := by
  apply Nat.card_eq_one_iff_unique.mp
  rw [← (Arche.Lessons.Simplicial.Components.certificate ℚ (border hs hn)).2 inferInstance]
  exact rank_zero h hs hn

/-- Euler's formula for a border that is a graph. -/
lemma balance (h : Plane (sp K)) (hs : s ∈ K.faces) (hn : s.Nonempty)
    (two : 2 ≤ Nat.card V) (small : ∀ t ∈ (border hs hn).faces, t.card ≤ 2) :
    Nat.card (Face (border hs hn) 1) = Nat.card (Face (border hs hn) 2) := by
  let L := border hs hn
  have q : ∀ i, 2 ≤ i → Nat.card (Face L (i+1)) = 0 := by
    intro i hi
    let _ : IsEmpty (Face L (i+1)) := ⟨fun t => by
      have u := small _ t.property.1
      have e := t.property.2
      omega⟩
    exact Nat.card_eq_zero_of_isEmpty
  have H := circle ℚ h hs hn
  have loop : finrank ℚ (Arche.Lessons.Simplicial.Chains.H ℚ L false 2) = 1 :=
    ((compare ℚ L false 0).some.trans H.1.some).finrank_eq.trans (finrank_self _)
  have z : ∀ i, 2 ≤ i → finrank ℚ (Arche.Lessons.Simplicial.Chains.H ℚ L false (i+1)) = 0 := by
    rintro (_|i) hi
    · omega
    let _ := H.2 (i+2) (by omega)
    rw [(compare ℚ L false i).some.finrank_eq, finrank_zero_of_subsingleton]
  have trunc (a : ℕ → ℕ) (ha : ∀ i, 2 ≤ i → a i = 0) :
      Arche.Lessons.Simplicial.Euler.alt (Nat.card V) (fun n => (a n : ℤ)) = (a 0 : ℤ) - a 1 := by
    unfold Arche.Lessons.Simplicial.Euler.alt
    rw [← Finset.sum_subset (Finset.range_mono two)
      (fun i _ h => by simp [ha i (le_of_not_gt (mt Finset.mem_range.mpr h))])]
    simp [Finset.sum_range_succ,sub_eq_add_neg]
  have e := Arche.Lessons.Simplicial.Euler.dimensions ℚ L
  rw [trunc _ q,trunc _ z,loop,show finrank ℚ (Arche.Lessons.Simplicial.Chains.H ℚ L false 1) = 1 from
    rank_zero h hs hn] at e
  exact_mod_cast sub_eq_zero.mp (e.trans (sub_self _))

end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.LinksRanks
