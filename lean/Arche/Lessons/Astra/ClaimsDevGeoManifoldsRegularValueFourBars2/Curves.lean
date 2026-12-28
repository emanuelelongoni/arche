import Arche.Lessons.Astra.ClaimsDevGeoManifoldsRegularValueFourBars2.Circles
import Arche.Lessons.Astra.ClaimsDevGeoManifoldsRegularValueFourBars2.Local
namespace Arche.Lessons.Astra.ClaimsDevGeoManifoldsRegularValueFourBars2.Curves
open Set
noncomputable section
open Metric Local Circles

lemma crossing {S T : Set ℂ} (con : IsPreconnected S) (ht : Curve T)
    (two : (S ∩ T).ncard = 2) : ¬ Curve (S ∪ T) := by
  rintro ⟨_,⟨chart⟩⟩
  obtain ⟨cht⟩ := ht.2
  let _ : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp con
  have op := (opened (inclusion (subset_union_right : T ⊆ S ∪ T))
    (continuous_inclusion _) (inclusion_injective _)).isOpen_range
  rw [range_inclusion] at op
  have ot : IsOpen {x : S | x.val ∈ T} :=
    op.preimage (continuous_inclusion (subset_union_left : S ⊆ S ∪ T))
  obtain ⟨a,b,ne,eq⟩ := ncard_eq_two.mp two
  have ha : a ∈ S ∩ T := by rw [eq]; simp
  have hb : b ∈ S ∩ T := by rw [eq]; simp
  have sing : {x : S | x.val ∈ T} ∩ {x : S | x.val ≠ b} = {x : S | x.val = a} := by
    ext x
    have e : x.val ∈ T ↔ x.val = a ∨ x.val = b := by
      have k := Set.ext_iff.mp eq x.val
      simpa [x.property] using k
    simp only [mem_inter_iff,mem_ofPred_eq,e]
    grind
  have cl : IsClopen {x : S | x.val = a} := by
    constructor
    swap
    · rw [← sing]
      exact ot.inter (isClosed_eq continuous_subtypeVal continuous_const).isOpen_compl
    · exact isClosed_eq continuous_subtypeVal continuous_const
  have all := cl.eq_univ ⟨⟨a,ha.1⟩,rfl⟩
  have bad : (⟨b,hb.1⟩ : S) ∈ {x : S | x.val = a} := by rw [all]; trivial
  exact ne (Eq.symm bad)

lemma ends (a b : ℂ) : ¬ Curve (segment ℝ a b) := by
  rintro ⟨_,⟨chart⟩⟩
  let d : segment ℝ a b → ℝ := fun x => ‖x.val-a‖
  have inj : Function.Injective d := by
    intro x y h
    apply Subtype.ext
    change ‖x.val-a‖ = ‖y.val-a‖ at h
    have hx := x.property
    have hy := y.property
    simp only [segment_eq_image'] at hx hy
    obtain ⟨t,ht,tx⟩ := hx
    obtain ⟨u,hu,uy⟩ := hy
    rw [← tx,← uy,add_sub_cancel_left,add_sub_cancel_left,norm_smul,norm_smul,
      Real.norm_of_nonneg ht.1,Real.norm_of_nonneg hu.1] at h
    rw [← tx,← uy]
    by_cases eq : b = a
    · simp [eq]
    rw [mul_right_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr eq)) h]
  have op := (opened d (by unfold d; fun_prop) inj).isOpen_range
  have z : (0 : ℝ) ∈ range d := ⟨⟨a,left_mem_segment ℝ a b⟩,by simp [d]⟩
  obtain ⟨r,hr,sub⟩ := isOpen_iff.mp op 0 z
  obtain ⟨x,hx⟩ := sub (show -r/2 ∈ ball (0:ℝ) r by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_neg (by linarith)]; linarith)
  have : 0 ≤ d x := norm_nonneg _
  linarith

theorem certificate :
    (∀ a : ℂ, ∀ r : ℝ, 0 < r → Curve (sphere a r)) ∧
    (∀ a b c : ℂ, ∀ r s t : ℝ, 0 < r → 0 < s → 0 < t →
      Disjoint (sphere a r) (sphere b s) → Disjoint (sphere a r) (sphere c t) →
      Disjoint (sphere b s) (sphere c t) → Curve (sphere a r ∪ sphere b s ∪ sphere c t)) ∧
    (∀ a b : ℂ, ∀ r s : ℝ, 0 < r → 0 < s → (sphere a r ∩ sphere b s).ncard = 2 →
      ¬ Curve (sphere a r ∪ sphere b s)) ∧
    ∀ a b : ℂ, ¬ Curve (segment ℝ a b) := by
  refine ⟨circle,three,?_,ends⟩
  intro a b r s _ hs h
  have dim : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank,Complex.finrank_real_complex]; norm_num
  exact crossing (isPreconnected_sphere dim a r) (circle b s hs) h
end
end Arche.Lessons.Astra.ClaimsDevGeoManifoldsRegularValueFourBars2.Curves
