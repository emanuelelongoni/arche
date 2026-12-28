import Arche.Lessons.Catalogue.Sylow.GeneralLinearByOrder

namespace Arche.Lessons.Astra.ClaimsGrpSylowConjugacy2.Lines
open Matrix Module Arche.Lessons.Catalogue.Sylow.SharedS08Flags
open Arche.Lessons.Catalogue.Sylow.GeneralLinearByOrder

noncomputable section
variable {p : ℕ} [Fact p.Prime]
abbrev Plane (p : ℕ) := Fin 2 → ZMod p
abbrev Group2 (p : ℕ) := GL (Fin 2) (ZMod p)
abbrev Line (p : ℕ) [Fact p.Prime] := {L : Submodule (ZMod p) (Plane p) // finrank (ZMod p) L = 1}

def flag (L : Line p) : CompleteFlag (ZMod p) (Plane p) 2 where
  space := ![⊥, L.val, ⊤]
  mono := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | exact le_rfl | exact bot_le | exact le_top | exact False.elim ((by decide : ¬ _) h)
  finrank_space := by
    intro j
    fin_cases j
    · exact Submodule.finrank_eq_zero.mpr rfl
    · exact L.property
    · exact (finrank_top (ZMod p) (Plane p)).trans (finrank_fin_fun (ZMod p) (n := 2))

def belongs (H : Subgroup (Group2 p)) (L : Submodule (ZMod p) (Plane p)) :=
  ∀ g : Group2 p, g ∈ H ↔ g.val.det = 1 ∧ ∀ v ∈ L, g.val *ᵥ v = v

lemma rows (g : Group2 p) :
    g ∈ U (ZMod p) 2 ↔ ∃ x : ZMod p, g.val = !![1,x;0,1] := by
  constructor
  · intro h
    refine ⟨g.val 0 1, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j
    · exact h.2 0
    · rfl
    · exact h.1 1 0 (by decide)
    · exact h.2 1
  · rintro ⟨x,hx⟩
    apply mem_U.mpr
    rw [hx]
    constructor
    · intro i j h
      fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim ((by decide : ¬ _) h)
    · intro i; fin_cases i <;> rfl

lemma standard : belongs (U (ZMod p) 2) (stdSpace (ZMod p) 2 1) := by
  intro g
  rw [rows]
  constructor
  · rintro ⟨x,hx⟩
    rw [hx]
    refine ⟨by simp [det_fin_two], ?_⟩
    intro v hv
    have hz : v 1 = 0 := mem_stdSpace.mp hv 1 (by decide)
    funext i
    fin_cases i <;> simp [mulVec,dotProduct,Fin.sum_univ_two,hz]
  · rintro ⟨hd,hf⟩
    have h := hf _ (single_mem_stdSpace (i := (0 : Fin 2)) (by decide))
    rw [mulVec_single_one] at h
    have h0 : g.val 0 0 = 1 := by simpa using congrFun h 0
    have h1 : g.val 1 0 = 0 := by simpa using congrFun h 1
    rw [det_fin_two,h0,h1,mul_zero,sub_zero,one_mul] at hd
    refine ⟨g.val 0 1, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> first | exact h0 | exact h1 | exact hd | rfl

lemma transport (S : Sylow p (Group2 p)) (hS : S.toSubgroup = U (ZMod p) 2)
    (g : Group2 p) : belongs (g • S : Sylow p (Group2 p))
      ((g • std (ZMod p) 2).space 1) := by
  intro a
  have det : (g⁻¹ * a * g).val.det = a.val.det := by
    rw [Units.val_mul,Units.val_mul,det_mul,det_mul,mul_right_comm,
      ← det_mul,← Units.val_mul,inv_mul_cancel,Units.val_one,det_one,one_mul]
  have mem : a ∈ (g • S : Sylow p (Group2 p)) ↔ g⁻¹ * a * g ∈ S := by
    constructor
    · rintro ⟨x,hx,rfl⟩
      change g⁻¹ * (g * x * g⁻¹) * g ∈ S
      simpa [mul_assoc] using hx
    · intro ha
      exact ⟨_,ha,show g * (g⁻¹ * a * g) * g⁻¹ = a by simp [mul_assoc]⟩
  change a ∈ (g • S : Sylow p (Group2 p)) ↔ _
  rw [mem]
  change g⁻¹ * a * g ∈ S.toSubgroup ↔ _
  rw [hS, standard _, det, smul_space]
  apply and_congr_right
  intro _
  have key (v : Plane p) :
      (g⁻¹ * a * g).val *ᵥ v = v ↔ a.val *ᵥ (g.val *ᵥ v) = g.val *ᵥ v := by
    rw [← (mulVecLin_injective g).eq_iff, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec,
      ← Units.val_mul, ← mul_assoc, mul_inv_cancel_left, Units.val_mul,mulVec_mulVec]
  constructor
  · rintro h _ ⟨v,hv,rfl⟩
    exact (key v).mp (h v hv)
  · exact fun h v hv => (key v).mpr (h _ ⟨v,hv,rfl⟩)

lemma stable {P : Sylow p (Group2 p)} {L : Line p} (h : belongs P L.val) :
    Fixes P (flag L) := by
  intro g hg
  apply smul_eq_of_le
  intro j v hv
  fin_cases j
  · have hv0 : v = 0 := (Submodule.mem_bot (R := ZMod p)).mp hv
    rw [hv0,mulVec_zero]
    exact Submodule.zero_mem _
  · rw [((h g).mp hg).2 v hv]; exact hv
  · exact Submodule.mem_top

theorem two_by_two (p : ℕ) [Fact p.Prime] :
    (∃ S : Sylow p (Group2 p), Nat.card S = p ∧ belongs S (stdSpace (ZMod p) 2 1) ∧
      ∀ g : Group2 p, g ∈ S ↔ ∃ x : ZMod p, g.val = !![1,x;0,1]) ∧
    (∀ L : Line p, ∃ S : Sylow p (Group2 p), belongs S L.val) ∧
    (∀ S : Sylow p (Group2 p), ∃! L : Line p, belongs S L.val) := by
  have h := sylow_of_gl (ZMod p) p 2
  obtain ⟨S,hS⟩ := h.sylow_U
  refine ⟨⟨S, ?_, ?_, ?_⟩, ?_, ?_⟩
  · change Nat.card S.toSubgroup = p
    rw [hS,h.card_U,Nat.card_zmod]
    simp
  · rw [hS]; exact standard
  · intro g
    change g ∈ S.toSubgroup ↔ _
    rw [hS,rows]
  · intro L
    obtain ⟨g,hg⟩ := exists_smul_std (flag L)
    have e := transport S hS g
    rw [hg] at e
    exact ⟨g • S,e⟩
  · intro P
    obtain ⟨g,rfl⟩ := MulAction.exists_smul_eq (Group2 p) S P
    let W := g • std (ZMod p) 2
    let L : Line p := ⟨W.space 1,W.finrank_space 1⟩
    have hb : belongs (g • S : Sylow p (Group2 p)) L.val := transport S hS g
    refine ⟨L,hb,?_⟩
    intro L' hL'
    have e := (h.fixes_one (g • S)).unique (stable hL') (stable hb)
    exact Subtype.ext (congrArg (fun w => w.space 1) e)

theorem first_axis (p : ℕ) [Fact p.Prime] :
    stdSpace (ZMod p) 2 1 = Submodule.span (ZMod p) {Pi.single (0 : Fin 2) 1} := by
  have h : {i : Fin 2 | i.val < 1} = {0} := by
    ext i; fin_cases i <;> simp
  rw [stdSpace,h,Set.image_singleton]

theorem any_order_p (H : Subgroup (Group2 p)) (hc : Nat.card H = p) :
    ∃ g : Group2 p, ∀ a : Group2 p,
      a ∈ H ↔ ∃ x : ZMod p, (g⁻¹ * a * g).val = !![1,x;0,1] := by
  obtain ⟨S,hS,_,hs⟩ := (two_by_two p).1
  let P := Sylow.ofCard H (hc.trans (hS.symm.trans S.card_eq_multiplicity))
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq (Group2 p) S P
  refine ⟨g,fun a => ?_⟩
  change a ∈ P ↔ _
  rw [← hg,← hs]
  constructor
  · rintro ⟨x,hx,rfl⟩
    change g⁻¹ * (g * x * g⁻¹) * g ∈ S
    simpa [mul_assoc] using hx
  · intro ha
    exact ⟨_,ha,show g * (g⁻¹ * a * g) * g⁻¹ = a by simp [mul_assoc]⟩

end
end Arche.Lessons.Astra.ClaimsGrpSylowConjugacy2.Lines
