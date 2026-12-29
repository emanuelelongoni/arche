import Arche.Lessons.Astra.NtPlacesNumbers3.Shared

namespace Arche.Lessons.Astra.NtPlacesNumbers3.Lift
noncomputable section
open Arche.Lessons.Astra.NtPlacesNumbers3 Shared

/-- The third coordinate 1 alone excludes norm zero, already modulo 8. -/
lemma nz (i j : ℤ) : N ⟨i,j,1⟩ ≠ 0 := by
  have t : ∀ a b : ZMod 8, a^3+6*b^3+36-18*a*b ≠ 0 := by decide
  intro h
  apply t i j
  have f := congrArg (Int.castRingHom (ZMod 8)) h
  simp only [N,one_pow,mul_one] at f
  simpa using f

private lemma early :
    ∀ p : Fin 12, (p.val = 5 ∨ p.val = 7 ∨ p.val = 11) →
      ∀ a b : Fin 11, let i : ℤ := a.val - (5:ℤ)
                       let j : ℤ := b.val - (5:ℤ)
                       2*|i| < p.val → 2*|j| < p.val →
                         (p.val = 5 → i = -2 → j ≠ 2) →
                         |N ⟨i,j,1⟩| < (p.val:ℤ)^3 := by decide +kernel

lemma estimate {i j t : ℤ} (ht : 6 ≤ t) (a : |i| ≤ t) (b : |j| ≤ t) :
    |N ⟨i,j,1⟩| < (2*t+1)^3 := by
  simp only [N,one_pow,mul_one]
  calc
    _ ≤ |i^3+6*j^3| + |(36:ℤ)| + |18*i*j| :=
      (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ |i|^3 + 6*|j|^3 + 36 + 18*|i| * |j| := by
      have hh := abs_add_le (i^3) (6*j^3)
      norm_num [abs_mul,abs_pow] at hh ⊢
      linarith
    _ ≤ t^3 + 6*t^3 + 36 + 18*t*t := by gcongr
    _ < _ := by
      have h := mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht)
      nlinarith

lemma narrow {p : ℕ} (a : Nat.Prime p) (b : 5 ≤ p) (x y : ZMod p) :
    ∃ i j : ℤ, (i : ZMod p) = x ∧ (j : ZMod p) = y ∧
      |N ⟨i,j,1⟩| < (p:ℤ)^3 := by
  have : Fact p.Prime := ⟨a⟩
  let i := x.valMinAbs
  let j := y.valMinAbs
  have ix : (i : ZMod p) = x := ZMod.coe_valMinAbs _
  have jy : (j : ZMod p) = y := ZMod.coe_valMinAbs _
  have odd := a.eq_two_or_odd.resolve_left (by omega)
  have ih := x.valMinAbs_mem_Ioc
  have jh := y.valMinAbs_mem_Ioc
  have hi : 2*|i| < (p:ℤ) := by
    obtain ⟨lo,up⟩ := ih
    unfold i
    rcases le_total 0 x.valMinAbs with e|e
    · rw [abs_of_nonneg e]; omega
    rw [abs_of_nonpos e]; omega
  have hj : 2*|j| < (p:ℤ) := by
    obtain ⟨lo,up⟩ := jh
    unfold j
    rcases le_total 0 y.valMinAbs with e|e
    · rw [abs_of_nonneg e]; omega
    rw [abs_of_nonpos e]; omega
  by_cases exc : p = 5 ∧ i = -2 ∧ j = 2
  · obtain ⟨rfl,e,f⟩ := exc
    rw [e] at ix
    rw [f] at jy
    exact ⟨3,2,(by rw [← sub_eq_zero,← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]; decide : ((3:ℤ) : ZMod 5) = ((-2:ℤ) : ZMod 5)).trans ix,jy,by decide⟩
  refine ⟨i,j,ix,jy,?_⟩
  by_cases big : 13 ≤ p
  · let t : ℤ := (p:ℤ)/2
    have e : (p:ℤ) = 2*t+1 := by unfold t; omega
    rw [e]
    exact estimate (by omega) (by omega) (by omega)
  have small : p = 5 ∨ p = 7 ∨ p = 11 := by
    have ex : p ≠ 9 := fun h => (by decide : ¬ Nat.Prime 9) (h ▸ a)
    omega
  have ii := abs_le.mp (show |i| ≤ 5 by omega)
  have jj := abs_le.mp (show |j| ≤ 5 by omega)
  obtain ⟨u,eu⟩ : ∃ u : Fin 11, (u.val:ℤ)-5 = i := ⟨⟨(i+5).toNat,by omega⟩,by simp; omega⟩
  obtain ⟨v,ev⟩ : ∃ v : Fin 11, (v.val:ℤ)-5 = j := ⟨⟨(j+5).toNat,by omega⟩,by simp; omega⟩
  have r := early ⟨p,by omega⟩ small u v
  dsimp only at r
  rw [eu,ev] at r
  exact r hi hj (by omega)

/-- A subspace stable under multiplication by θ. Shift and normalise
so the last coordinate is 1. At 2 and 3 the shift is nilpotent. -/
lemma small {p : ℕ} (a : Nat.Prime p)
    (P : ZMod p → ZMod p → ZMod p → Prop)
    (scale : ∀ x y z k, P x y z → P (k*x) (k*y) (k*z))
    (shift : ∀ x y z, P x y z → P (6*z) x y)
    (some : ∃ x y z, P x y z ∧ ¬(x = 0 ∧ y = 0 ∧ z = 0)) :
    ∃ i j : ℤ, P i j 1 ∧ |N ⟨i,j,1⟩| < (p:ℤ)^3 := by
  have : Fact p.Prime := ⟨a⟩
  obtain ⟨x,y,z,h,ne⟩ := some
  obtain ⟨u,v,w,g,t⟩ : ∃ u v w, P u v w ∧ w ≠ 0 := by
    by_cases hz : z = 0
    · by_cases hy : y = 0
      · exact ⟨_,_,_,shift _ _ _ (shift _ _ _ h),fun hx => ne ⟨hx,hy,hz⟩⟩
      exact ⟨_,_,_,shift _ _ _ h,hy⟩
    exact ⟨_,_,_,h,hz⟩
  have one (u v w : ZMod p) (g : P u v w) (t : w ≠ 0) : P (w⁻¹*u) (w⁻¹*v) 1 := by
    simpa [t] using scale _ _ _ w⁻¹ g
  by_cases big : 5 ≤ p
  · obtain ⟨i,j,hi,hj,b⟩ := narrow a big (w⁻¹*u) (w⁻¹*v)
    exact ⟨i,j,by rw [hi,hj]; exact one _ _ _ g t,b⟩
  have pt : p = 2 ∨ p = 3 := by
    have := a.eq_two_or_odd
    have := a.two_le
    omega
  have zero : (6:ZMod p) = 0 := by
    rw [← Nat.cast_ofNat (n := 6),ZMod.natCast_eq_zero_iff]
    rcases pt with rfl|rfl <;> decide
  have zz : P 0 0 1 := by
    have go (x y z : ZMod p) (h : P x y z) : P 0 x y := by simpa [zero] using shift x y z h
    by_cases e : x = 0
    · subst x
      by_cases f : y = 0
      · subst y
        simpa using one 0 0 z h (fun hz => ne ⟨rfl,rfl,hz⟩)
      simpa using one 0 0 y (go _ _ _ h) f
    simpa using one 0 0 x (go _ _ _ (go _ _ _ h)) e
  rcases pt with rfl|rfl
  · exact ⟨4,2,by simpa only [show ((4:ℤ) : ZMod 2) = 0 by rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; decide,
        show ((2:ℤ) : ZMod 2) = 0 by rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; decide] using zz,by decide⟩
  exact ⟨-3,0,by simpa only [show ((-3:ℤ) : ZMod 3) = 0 by rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; decide,Int.cast_zero] using zz,by decide⟩

end
end Arche.Lessons.Astra.NtPlacesNumbers3.Lift

