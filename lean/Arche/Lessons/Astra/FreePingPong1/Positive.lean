import Mathlib
import Arche.Lessons.Astra.FreePingPong1.Shared


namespace Arche.Lessons.Astra.FreePingPong1.Positive

open Mobius Shared ModularGroup Monoid.CoprodI

abbrev Good (P : Mat) := 0 ≤ P 0 0 ∧ 0 ≤ P 0 1 ∧ 0 ≤ P 1 0 ∧ 0 ≤ P 1 1 ∧
  3 ≤ P 0 0 + P 0 1 + P 1 0 + P 1 1

lemma more {P : Mat} (hp : P = 1 ∨ Good P) : Good (T*P) ∧ Good (L*P) := by
  rcases hp with rfl|⟨a,b,c,d,e⟩
  · decide
  have l (i j : Fin 2) : (L*P) i j = L i 0 * P 0 j + L i 1 * P 1 j := by change (L.val * P.val) i j = _; rw [Matrix.mul_apply,Fin.sum_univ_two]; rfl
  have t (i j : Fin 2) : (T*P) i j = T i 0 * P 0 j + T i 1 * P 1 j := by change (T.val * P.val) i j = _; rw [Matrix.mul_apply,Fin.sum_univ_two]; rfl
  simp only [Good,l,t]
  simp [T,L]
  omega

lemma pairT : bar S * bar U = bar T := by
  have inv : (bar S)⁻¹ = bar S := inv_eq_of_mul_eq_one_right (by
    rw [← sq,← map_pow]; exact (ker _).mpr (.inr sqS))
  rw [← eqT,map_mul,map_inv,inv]

lemma pairL : bar S * bar (U^2) = bar L := by
  have inv : (bar S)⁻¹ = bar S := inv_eq_of_mul_eq_one_right (by
    rw [← sq,← map_pow]; exact (ker _).mpr (.inr sqS))
  rw [← eqL,map_mul,map_inv,inv]

abbrev Tail (P R : Mat) := (P = 1 ∨ Good P) ∧ (R = 1 ∨ R = S)
abbrev StartsS (w : Word Cy) := w.fstIdx = some false ∧
  ∃ P R, Tail P R ∧ (Good P ∨ R = S) ∧ f w.prod = bar P * bar R
abbrev StartsU (w : Word Cy) := w.fstIdx = some true ∧
  ∃ V P R, (V = U ∨ V = U^2) ∧ Tail P R ∧ f w.prod = bar V * (bar P * bar R)

lemma shape (w : Word Cy) : (w.fstIdx = none ∧ w.prod = 1) ∨ StartsS w ∨ StartsU w := by
  induction w using Word.consRecOn with
  | empty => exact .inl ⟨rfl,Word.prod_empty⟩
  | cons i m w diff ne ih =>
    have val := Word.prod_cons i m w ne diff
    cases i
    · have eq : m = unitGen false := (by decide : ∀ a : Cy false, a ≠ 1 → a = unitGen false) m ne
      refine .inr (.inl ⟨Word.fstIdx_cons ..,?_⟩)
      rw [val,map_mul,eq,image,show gen false = bar S from rfl]
      rcases ih with ⟨_,e⟩ | ⟨e,_⟩ | ⟨_,V,P,R,hv,⟨hp,hr⟩,h⟩
      · exact ⟨1,S,⟨.inl rfl,.inr rfl⟩,.inr rfl,by rw [e,map_one,map_one,mul_one,one_mul]⟩
      · exact (diff e).elim
      · rw [h,← mul_assoc]
        rcases hv with rfl | rfl
        · exact ⟨T*P,R,⟨.inr (more hp).1,hr⟩,.inl (more hp).1,by rw [pairT,map_mul,mul_assoc]⟩
        · exact ⟨L*P,R,⟨.inr (more hp).2,hr⟩,.inl (more hp).2,by rw [pairL,map_mul,mul_assoc]⟩
    · obtain ⟨V,hv,e⟩ : ∃ V, (V = U ∨ V = U^2) ∧ inc true m = bar V := by
        have h : m = unitGen true ∨ m = unitGen true ^ 2 :=
          (by decide : ∀ a : Cy true, a ≠ 1 → a = unitGen true ∨ a = unitGen true ^ 2) m ne
        have a : inc true (unitGen true) = bar U := pow_one _
        rcases h with rfl|rfl
        · exact ⟨_,.inl rfl,a⟩
        · exact ⟨_,.inr rfl,by rw [map_pow,a,map_pow]⟩
      refine .inr (.inr ⟨Word.fstIdx_cons ..,V,?_⟩)
      rw [val,map_mul,lift_of,e]
      rcases ih with ⟨_,z⟩|⟨_,P,R,t,_,h⟩|⟨z,_⟩
      · exact ⟨1,1,hv,⟨.inl rfl,.inl rfl⟩,by simp [z]⟩
      · exact ⟨P,R,hv,t,by rw [h]⟩
      · exact (diff z).elim

-- Removing the two endpoints leaves one of six matrices, up to sign.
lemma ends {V P R : Mat} (hv : V = 1 ∨ V = U ∨ V = U^2) (t : Tail P R)
    (h : bar V * (bar P * bar R) = 1) : V = 1 ∧ P = 1 ∧ R = 1 := by
  have e : bar P = bar (V⁻¹ * R⁻¹) := by
    rw [map_mul,map_inv,map_inv]
    have e1 : bar P * bar R = (bar V)⁻¹ := eq_inv_of_mul_eq_one_right h
    exact eq_mul_inv_of_mul_eq e1
  have alt := (bar_eq _ _).mp e.symm
  obtain ⟨hp,hr⟩ := t
  rcases alt with rfl|rfl <;> rcases hv with rfl|rfl|rfl <;> rcases hr with rfl|rfl <;>
    revert hp <;> decide +kernel

theorem certificate : Claim := by
  apply conclude
  apply (injective_iff_map_eq_one f).mpr
  rw [Word.equiv.forall_congr_left]
  intro w h
  change f w.prod = 1 at h
  change w.prod = 1
  rcases shape w with ⟨_,e⟩|⟨_,P,R,t,a,e⟩|⟨_,V,P,R,v,t,e⟩
  · exact e
  · obtain ⟨_,rfl,rfl⟩ := ends (V := 1) (.inl rfl) t (by rw [map_one,one_mul,← e,h])
    revert a
    exact fun a => ((by decide : ¬ (Good 1 ∨ (1 : Mat) = S)) a).elim
  · have one := (ends (.inr v) t (e.symm.trans h)).1
    rw [one] at v
    exact ((by decide : ¬ ((1 : Mat) = U ∨ (1 : Mat) = U^2)) v).elim

end Arche.Lessons.Astra.FreePingPong1.Positive
