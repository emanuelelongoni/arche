import Mathlib

/-! Certificate of `grp.abelian.false-equal-quotients-equal-subgroups.witness`. Written by DeepSeek V4.1 Flash, read against the text by two Opus 5.6 readers. -/

namespace Arche.Lessons.EasyPieces.EqualQuotients

abbrev G := Fin 2 → ℤ

def v : G := ![2, 0]
def w : G := ![0, 2]

def H : AddSubgroup G := AddSubgroup.zmultiples v
def H' : AddSubgroup G := AddSubgroup.zmultiples w

lemma w_mem_H' : w ∈ H' := by
  rw [H']
  exact ⟨1, by simp⟩

lemma w_not_mem_H : w ∉ H := by
  intro hw
  rw [H] at hw
  rcases hw with ⟨k, hk⟩
  have hcontra : (2 : ℤ) = 0 := by
    simpa [v, w] using congrArg (fun x : G => x 1) hk
  norm_num at hcontra

lemma H_ne_H' : H ≠ H' := by
  intro hEq
  have hw : w ∈ H := by
    simpa [hEq] using w_mem_H'
  exact w_not_mem_H hw

def fH : G →+ ZMod 2 × ℤ where
  toFun x := ((x 0 : ZMod 2), x 1)
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

def fH' : G →+ ZMod 2 × ℤ where
  toFun x := ((x 1 : ZMod 2), x 0)
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

lemma fH_surj : Function.Surjective fH := by
  rintro ⟨a, b⟩
  refine ⟨![(a.val : ℤ), b], ?_⟩
  ext
  · simp [fH]
  · simp [fH]

lemma fH'_surj : Function.Surjective fH' := by
  rintro ⟨a, b⟩
  refine ⟨![b, (a.val : ℤ)], ?_⟩
  ext
  · simp [fH']
  · simp [fH']

lemma ker_fH : fH.ker = H := by
  ext x
  constructor
  · intro hx
    simp only [AddMonoidHom.mem_ker] at hx
    have hx0 : (x 0 : ZMod 2) = 0 := congrArg Prod.fst hx
    have hx1 : x 1 = 0 := congrArg Prod.snd hx
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hx0
    rcases hx0 with ⟨k, hk⟩
    rw [H]
    refine ⟨k, ?_⟩
    funext i
    fin_cases i
    · simp [v, hk, mul_comm]
    · simp [v, hx1]
  · intro hx
    rw [H] at hx
    rcases hx with ⟨k, hk⟩
    simp only [AddMonoidHom.mem_ker]
    rw [← hk]
    apply Prod.ext
    · change (((k • v : G) 0 : ℤ) : ZMod 2) = 0
      have hv0 : ((k • v : G) 0 : ℤ) = k * 2 := by simp [v]
      rw [hv0, Int.cast_mul]
      have h2 : ((2 : ℤ) : ZMod 2) = 0 := by
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
        norm_num
      rw [h2, mul_zero]
    · change (k • v : G) 1 = 0
      simp [v]

lemma ker_fH' : fH'.ker = H' := by
  ext x
  constructor
  · intro hx
    simp only [AddMonoidHom.mem_ker] at hx
    have hx1 : (x 1 : ZMod 2) = 0 := congrArg Prod.fst hx
    have hx0 : x 0 = 0 := congrArg Prod.snd hx
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hx1
    rcases hx1 with ⟨k, hk⟩
    rw [H']
    refine ⟨k, ?_⟩
    funext i
    fin_cases i
    · simp [w, hx0]
    · simp [w, hk, mul_comm]
  · intro hx
    rw [H'] at hx
    rcases hx with ⟨k, hk⟩
    simp only [AddMonoidHom.mem_ker]
    rw [← hk]
    apply Prod.ext
    · change (((k • w : G) 1 : ℤ) : ZMod 2) = 0
      have hw1 : ((k • w : G) 1 : ℤ) = k * 2 := by simp [w]
      rw [hw1, Int.cast_mul]
      have h2 : ((2 : ℤ) : ZMod 2) = 0 := by
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
        norm_num
      rw [h2, mul_zero]
    · change (k • w : G) 0 = 0
      simp [w]

def swapG : G ≃+ G where
  toFun x := fun i => x (Equiv.swap 0 1 i)
  invFun x := fun i => x (Equiv.swap 0 1 i)
  left_inv x := by
    funext i
    simp
  right_inv x := by
    funext i
    simp
  map_add' x y := by
    funext i
    simp

lemma swap_maps_H : H.map swapG.toAddMonoidHom = H' := by
  rw [H, H']
  rw [AddMonoidHom.map_zmultiples]
  congr 1
  funext i
  fin_cases i <;> simp [swapG, v, w]

noncomputable def quotEquivH : G ⧸ H ≃+ ZMod 2 × ℤ :=
  (QuotientAddGroup.quotientAddEquivOfEq ker_fH.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective fH fH_surj)

noncomputable def quotEquivH' : G ⧸ H' ≃+ ZMod 2 × ℤ :=
  (QuotientAddGroup.quotientAddEquivOfEq ker_fH'.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective fH' fH'_surj)

noncomputable def quotIso : G ⧸ H ≃+ G ⧸ H' :=
  quotEquivH.trans quotEquivH'.symm

def FalseClaim : Prop :=
  ∀ (n : ℕ) (H H' : AddSubgroup (Fin n → ℤ)),
    Nonempty ((Fin n → ℤ) ⧸ H ≃+ (Fin n → ℤ) ⧸ H') → H = H'

theorem false_claim_fails : ¬ FalseClaim := by
  intro h
  exact H_ne_H' (h 2 H H' ⟨quotIso⟩)

theorem main : w ∈ H' ∧ w ∉ H ∧ H ≠ H' ∧
    Nonempty (G ⧸ H ≃+ G ⧸ H') ∧
    Nonempty (G ⧸ H ≃+ ZMod 2 × ℤ) ∧ Nonempty (G ⧸ H' ≃+ ZMod 2 × ℤ) ∧
    H.map swapG.toAddMonoidHom = H' ∧ ¬ FalseClaim := by
  exact ⟨w_mem_H', w_not_mem_H, H_ne_H', ⟨quotIso⟩, ⟨quotEquivH⟩, ⟨quotEquivH'⟩,
    swap_maps_H, false_claim_fails⟩

end Arche.Lessons.EasyPieces.EqualQuotients