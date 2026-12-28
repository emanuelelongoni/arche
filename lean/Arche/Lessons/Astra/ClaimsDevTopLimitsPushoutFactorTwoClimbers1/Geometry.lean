import Arche.Lessons.Astra.ClaimsDevTopLimitsPushoutFactorTwoClimbers1.Shared

namespace Arche.Lessons.Astra.ClaimsDevTopLimitsPushoutFactorTwoClimbers1.Geometry
open Shared Set

variable {f g : ℝ → ℝ}

lemma heights (hf : Hill f) (i : I) :
    f '' seg i = Icc (lo f i) (hi f i) := by
  obtain ⟨a,b,ha,hf⟩ := hf.affine i
  have hc : ContinuousOn f (seg i) :=
    (show Continuous (fun x : ℝ => a*x+b) by fun_prop).continuousOn.congr hf
  have hl : (i.val : ℝ) ≤ i.val + 1 := by linarith
  have hp : (i.val : ℝ) ∈ seg i := left_mem_Icc.mpr hl
  have hq : (i.val : ℝ)+1 ∈ seg i := right_mem_Icc.mpr hl
  unfold lo hi
  rcases lt_or_gt_of_ne ha with h|h
  · have hanti : AntitoneOn f (seg i) := by
      intro x hx y hy hxy
      rw [hf x hx, hf y hy]
      exact add_le_add_left (mul_le_mul_of_nonpos_left hxy h.le) _
    rw [min_eq_right (hanti hp hq hl),max_eq_left (hanti hp hq hl)]
    exact hc.image_Icc_of_antitoneOn hl hanti
  · have hmono : MonotoneOn f (seg i) := by
      intro x hx y hy hxy
      rw [hf x hx, hf y hy]
      exact add_le_add_left (mul_le_mul_of_nonneg_left hxy h.le) _
    rw [min_eq_left (hmono hp hq hl),max_eq_right (hmono hp hq hl)]
    exact hc.image_Icc_of_monotoneOn hl hmono

lemma inverse_piece (hf : Hill f) (i : I) :
    ∃ a b : ℝ, a ≠ 0 ∧ ∀ h x, x ∈ seg i ∧ f x = h ↔
      h ∈ Icc (lo f i) (hi f i) ∧ x = a*h+b := by
  obtain ⟨a,b,ha,eq⟩ := hf.affine i
  have inv (x : ℝ) (hx : x ∈ seg i) : x = a⁻¹ * f x + -(a⁻¹ * b) := by
    rw [eq x hx]; field_simp; ring
  refine ⟨a⁻¹,-(a⁻¹*b),inv_ne_zero ha, fun h x => ?_⟩
  rw [← heights hf i]
  constructor
  · rintro ⟨hx,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,inv x hx⟩
  · rintro ⟨⟨y,hy,rfl⟩,rfl⟩
    rw [← inv y hy]
    exact ⟨hy,rfl⟩

lemma parametrization (hf : Hill f) (hg : Hill g) (e : Cell) :
    ∃ a b c d : ℝ, a ≠ 0 ∧ c ≠ 0 ∧ ∀ (h : ℝ) (p : Pt),
      onCell f g p e ∧ f p.1 = h ↔
        h ∈ Icc (bot f g e) (top f g e) ∧ p = (a*h+b,c*h+d) := by
  obtain ⟨a,b,ha,hf⟩ := inverse_piece hf e.1
  obtain ⟨c,d,hc,hg⟩ := inverse_piece hg e.2
  refine ⟨a,b,c,d,ha,hc,fun h p => ?_⟩
  have eq : onCell f g p e ∧ f p.1 = h ↔
      (p.1 ∈ seg e.1 ∧ f p.1 = h) ∧ (p.2 ∈ seg e.2 ∧ g p.2 = h) := by
    unfold onCell; grind
  rw [eq, hf, hg]
  simp only [mem_Icc, bot, top, max_le_iff, le_min_iff, Prod.ext_iff]
  tauto

lemma matching (hf : Hill f) (hg : Hill g) (e : Cell) (h : ℝ) :
    ((∃ p, onCell f g p e ∧ f p.1 = h) ↔ h ∈ Icc (bot f g e) (top f g e)) ∧
    ((∃! p, onCell f g p e ∧ f p.1 = h) ↔ h ∈ Icc (bot f g e) (top f g e)) := by
  obtain ⟨a,b,c,d,_,_,eq⟩ := parametrization hf hg e
  have one (hh : h ∈ Icc (bot f g e) (top f g e)) :
      ∃! p, onCell f g p e ∧ f p.1 = h :=
    ⟨_,(eq h _).mpr ⟨hh,rfl⟩,fun p hp => ((eq h p).mp hp).2⟩
  have mem : (∃ p, onCell f g p e ∧ f p.1 = h) → h ∈ Icc (bot f g e) (top f g e) := by
    rintro ⟨p,hp⟩
    exact ((eq h p).mp hp).1
  exact ⟨⟨mem,fun hh => (one hh).exists⟩,⟨fun hp => mem hp.exists,one⟩⟩

lemma ends (hf : Hill f) (hg : Hill g) :
    ∀ e ∈ edges f g, ∃ x y, x ≠ y ∧ ∀ z, inc f g z e ↔ z = x ∨ z = y := by
  intro e he
  have lt : bot f g e < top f g e := (Finset.mem_filter.mp he).2
  obtain ⟨x,⟨hx,h₁⟩,ux⟩ := (matching hf hg e _).2.mpr (left_mem_Icc.mpr lt.le)
  obtain ⟨y,⟨hy,h₂⟩,uy⟩ := (matching hf hg e _).2.mpr (right_mem_Icc.mpr lt.le)
  refine ⟨x,y,?_,fun z => ?_⟩
  · rintro rfl; exact lt.ne (h₁.symm.trans h₂)
  constructor
  · rintro ⟨h,h'|h'⟩
    · exact .inl (ux z ⟨h,h'⟩)
    · exact .inr (uy z ⟨h,h'⟩)
  · rintro (rfl|rfl)
    · exact ⟨hx,.inl h₁⟩
    · exact ⟨hy,.inr h₂⟩

end Arche.Lessons.Astra.ClaimsDevTopLimitsPushoutFactorTwoClimbers1.Geometry
