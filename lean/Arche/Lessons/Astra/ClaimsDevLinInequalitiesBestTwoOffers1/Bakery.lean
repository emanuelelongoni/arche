import Mathlib

open Set

namespace Arche.Lessons.Astra.ClaimsDevLinInequalitiesBestTwoOffers1.Bakery

def plans₃ : Set (ℝ × ℝ × ℝ) :=
  {x | 0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2 ∧
    x.1 + x.2.1 + x.2.2 ≤ 4 ∧ x.1 + 3*x.2.1 + 2*x.2.2 ≤ 6}

noncomputable def value₃ (x : ℝ × ℝ × ℝ) : ℝ := 3*x.1 + 5*x.2.1 + (7/2)*x.2.2

theorem m2 :
    IsGreatest (value₃ '' plans₃) 14 ∧ (3,1,0) ∈ plans₃ ∧ value₃ (3,1,0) = 14 := by
  have hf : (3,1,0) ∈ plans₃ := by norm_num [plans₃]
  have hv : value₃ (3,1,0) = 14 := by norm_num [value₃]
  refine ⟨⟨⟨_,hf,hv⟩, ?_⟩, hf, hv⟩
  rintro _ ⟨⟨x,y,z⟩,⟨_,_,hz,ha,hb⟩,rfl⟩
  unfold value₃
  change 0 ≤ z at hz
  change x+y+z ≤ 4 at ha
  change x+3*y+2*z ≤ 6 at hb
  linarith

def plans (h : ℝ) : Set (ℝ × ℝ) :=
  {x | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1+x.2 ≤ 4+h ∧ x.1+3*x.2 ≤ 6}

def value (x : ℝ × ℝ) : ℝ := 3*x.1 + 5*x.2

noncomputable def best (h : ℝ) : ℝ := sSup (value '' plans h)

private theorem attained (h : ℝ) (hh : -4 ≤ h) :
    IsGreatest (value '' plans h) (best h) := by
  have bounded : ∀ x ∈ plans h, value x ≤ 14+2*h := by
    rintro ⟨x,y⟩ ⟨_,_,ha,hb⟩
    dsimp [value] at *
    linarith
  have ex : ∃ v, IsGreatest (value '' plans h) v := by
    by_cases hl : h < -2
    · refine ⟨5*(4+h), ⟨⟨(0,4+h), ?_, ?_⟩, ?_⟩⟩
      · change 0 ≤ (0:ℝ) ∧ 0 ≤ 4+h ∧ 0+(4+h) ≤ 4+h ∧ 0+3*(4+h) ≤ 6
        exact ⟨le_rfl, by linarith, by linarith, by linarith⟩
      · simp [value]
      · rintro _ ⟨⟨x,y⟩,⟨hx,_,ha,_⟩,rfl⟩
        dsimp [value] at *
        linarith
    · by_cases hr : 2 < h
      · refine ⟨18, ⟨⟨(6,0), ?_, by norm_num [value]⟩, ?_⟩⟩
        · change 0 ≤ (6:ℝ) ∧ 0 ≤ (0:ℝ) ∧ 6+0 ≤ 4+h ∧ 6+3*0 ≤ 6
          exact ⟨by norm_num, le_rfl, by linarith, by norm_num⟩
        · rintro _ ⟨⟨x,y⟩,⟨_,hy,_,hb⟩,rfl⟩
          dsimp [value] at *
          linarith
      · refine ⟨14+2*h, ⟨⟨(3+3*h/2,1-h/2), ?_, ?_⟩, ?_⟩⟩
        · change 0 ≤ 3+3*h/2 ∧ 0 ≤ 1-h/2 ∧
            (3+3*h/2)+(1-h/2) ≤ 4+h ∧ (3+3*h/2)+3*(1-h/2) ≤ 6
          exact ⟨by linarith, by linarith, by linarith, by linarith⟩
        · dsimp [value]
          ring
        · rintro _ ⟨x,hx,rfl⟩
          exact bounded x hx
  obtain ⟨v,hv⟩ := ex
  simpa only [best, hv.csSup_eq] using hv

theorem m4 :
    (∀ h : ℝ, -4 ≤ h → IsGreatest (value '' plans h) (best h) ∧
      best h ≤ 14+2*h ∧ (best h = 14+2*h ↔ -2 ≤ h ∧ h ≤ 2)) ∧ best 3 = 18 := by
  constructor
  · intro h hh
    have hm := attained h hh
    obtain ⟨⟨x,y⟩, ⟨hx,hy,ha,hb⟩,he⟩ := hm.1
    dsimp [value] at he ha hb hx hy
    refine ⟨hm, by linarith, ?_⟩
    constructor
    · intro hEq
      have ea : x+y = 4+h := by linarith
      have eb : x+3*y = 6 := by linarith
      constructor <;> linarith
    · rintro ⟨hl,hr⟩
      have hf : (3+3*h/2,1-h/2) ∈ plans h := by
        change 0 ≤ 3+3*h/2 ∧ 0 ≤ 1-h/2 ∧
          (3+3*h/2)+(1-h/2) ≤ 4+h ∧ (3+3*h/2)+3*(1-h/2) ≤ 6
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      have q := hm.2 (show value (3+3*h/2,1-h/2) ∈ value '' plans h from ⟨_,hf,rfl⟩)
      dsimp [value] at q
      linarith
  · have hm := attained 3 (by norm_num)
    have hf : (6,0) ∈ plans 3 := by norm_num [plans]
    have hlo := hm.2 (show value (6,0) ∈ value '' plans 3 from ⟨_,hf,rfl⟩)
    obtain ⟨⟨x,y⟩, ⟨_,hy,_,hb⟩, he⟩ := hm.1
    norm_num [value] at hlo
    dsimp [value] at he hb hy
    linarith

end Arche.Lessons.Astra.ClaimsDevLinInequalitiesBestTwoOffers1.Bakery
