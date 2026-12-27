import Arche.Lessons.LebesgueMeasure.Staircase

open Set Real Arche.Lessons.LebesgueMeasure.Staircase
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaLebesgueAbsolutelyContinuousClimbWithoutSlope2.Stair

def tail (u : Bits) : Bits := fun i => u (i+1)
def put (j : Fin 2) (u : Bits) : Bits := fun i => Nat.casesOn i j u

lemma pair (u : Bits) : posn u = (2 * (u 0 : ℝ) + posn (tail u))/3 ∧
    ofDigits u = ((u 0 : ℝ) + ofDigits (tail u))/2 := by
  constructor
  · unfold posn
    rw [ofDigits_eq_sum_add_ofDigits (tern u) 1]
    change _ + _ * ofDigits (tern (tail u)) = _
    have h : (tern u 0 : ℝ) = 2 * (u 0 : ℝ) := by
      unfold tern
      generalize u 0 = i
      fin_cases i <;> norm_num
    simp [ofDigitsTerm,h]
    ring
  · rw [ofDigits_eq_sum_add_ofDigits u 1]
    change _ + _ * ofDigits (tail u) = _
    simp [ofDigitsTerm]
    ring

lemma code (x : ℝ) (hx : 0 ≤ x) : (vals x).Nonempty :=
  ⟨_,fun _ => 0,by
    change posn (fun _ => 0) ≤ x
    simpa [posn,tern,ofDigits,ofDigitsTerm] using hx,rfl⟩

lemma under {x : ℝ} (u : Bits) (h : posn u ≤ x) : ofDigits u ≤ stair x := by
  apply le_csSup _ (show ofDigits u ∈ vals x from ⟨u,h,rfl⟩)
  exact ⟨1,by rintro _ ⟨v,_,rfl⟩; exact ofDigits_le_one v⟩

lemma left {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : stair (x/3) = stair x / 2 := by
  apply le_antisymm
  · apply csSup_le (code _ (div_nonneg hx.1 (by norm_num)))
    rintro _ ⟨u,hu,rfl⟩
    change posn u ≤ x/3 at hu
    rw [(pair u).1] at hu
    have z : u 0 = 0 := by
      by_contra h
      rw [show u 0 = 1 by omega] at hu
      norm_num at hu
      have hn : 0 ≤ posn (tail u) := ofDigits_nonneg _
      linarith [hx.2]
    rw [z] at hu
    norm_num at hu
    rw [(pair u).2,z]
    norm_num
    linarith [under (x:=x) (tail u) (by linarith)]
  · rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    apply csSup_le (code x hx.1)
    rintro _ ⟨u,hu,rfl⟩
    change posn u ≤ x at hu
    have h := under (x:=x/3) (put 0 u) (by
      rw [(pair _).1]
      change (2 * ((0:Fin 2):ℝ) + posn u)/3 ≤ x/3
      norm_num
      linarith)
    rw [(pair _).2] at h
    change (((0:Fin 2):ℝ) + ofDigits u)/2 ≤ _ at h
    norm_num at h
    linarith

lemma right {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : stair ((2+x)/3) = (1+stair x)/2 := by
  apply le_antisymm
  · apply csSup_le (code _ (by linarith [hx.1]))
    rintro _ ⟨u,hu,rfl⟩
    change posn u ≤ (2+x)/3 at hu
    rw [(pair u).1] at hu
    rw [(pair u).2]
    by_cases z : u 0 = 0
    · have hn := witness.2.1 (left_mem_Icc.mpr zero_le_one) hx hx.1
      rw [witness.2.2.2.1] at hn
      rw [z]
      norm_num
      linarith [ofDigits_le_one (tail u)]
    · have e : u 0 = 1 := by omega
      rw [e] at hu ⊢
      norm_num at hu ⊢
      linarith [under (x:=x) (tail u) (by linarith)]
  · rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2), ← le_sub_iff_add_le']
    apply csSup_le (code x hx.1)
    rintro _ ⟨u,hu,rfl⟩
    change posn u ≤ x at hu
    have h := under (x:=(2+x)/3) (put 1 u) (by
      rw [(pair _).1]
      change (2 * ((1:Fin 2):ℝ) + posn u)/3 ≤ (2+x)/3
      norm_num
      linarith)
    rw [(pair _).2] at h
    change (((1:Fin 2):ℝ) + ofDigits u)/2 ≤ _ at h
    norm_num at h
    linarith

def alternating : Bits := fun i => ⟨i % 2, by omega⟩

lemma alternating_value : posn alternating = 1/4 ∧ ofDigits alternating = 1/3 := by
  have h : tail (tail alternating) = alternating := by
    funext i
    apply Fin.ext
    simp [tail,alternating]
    omega
  have a := pair alternating
  have b := pair (tail alternating)
  rw [h] at b
  rw [show alternating 0 = 0 by rfl] at a
  rw [show tail alternating 0 = 1 by rfl] at b
  norm_num at a b
  constructor <;> linarith

theorem certificate :
    12 * stair (1/2) = 6 ∧ 12 * stair (1/9) = 3 ∧ 12 * stair (8/9) = 9 ∧
    12 * stair (1/4) = 4 ∧ posn alternating = 1/4 ∧ ofDigits alternating = 1/3 := by
  have hl := left (x:=1) (by norm_num)
  have hr := right (x:=0) (by norm_num)
  rw [witness.2.2.2.2.1] at hl
  rw [witness.2.2.2.1,add_zero] at hr
  have h1 := left (x:=1/3) (by norm_num)
  have h2 := right (x:=2/3) (by norm_num)
  have h3 := left (x:=3/4) (by norm_num)
  have h4 := right (x:=1/4) (by norm_num)
  norm_num at h1 h2 h3 h4
  refine ⟨?_,by linarith,by linarith,by linarith,alternating_value⟩
  have lo : stair (1/3) ≤ stair (1/2) := witness.2.1 (by norm_num) (by norm_num) (by norm_num)
  have hi : stair (1/2) ≤ stair (2/3) := witness.2.1 (by norm_num) (by norm_num) (by norm_num)
  linarith

end Arche.Lessons.Astra.ClaimsDevAnaLebesgueAbsolutelyContinuousClimbWithoutSlope2.Stair
