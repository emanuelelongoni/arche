import Arche.Lessons.Dynamics.VanDerWaerden

namespace Arche.Lessons.Astra.ClaimsRamsey1.Steps
open Arche.Lessons.Dynamics.VanDerWaerden

/-- Inductively find a row of k+1 terms having the color of a times its step.
The two questions use respectively k = b and a = 1. -/
lemma row (a k : ℕ) (ha : 0 < a) (hk : 0 < k) (c : ℕ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ g : ℕ → Fin c, ∃ y d : ℕ,
      1 ≤ y ∧ 1 ≤ d ∧ a*d ≤ N ∧
      ∀ i ≤ k, y+i*d ≤ N ∧ g (y+i*d) = g (a*d) := by
  induction c with
  | zero => exact ⟨1, le_rfl, fun g => Fin.elim0 (g 1)⟩
  | succ c ih =>
    obtain ⟨M,hM,ih⟩ := ih
    obtain ⟨W,hW⟩ := finiteProgression (k*M+1) (c+1) (by omega) (by omega)
    refine ⟨W + a*W*M + 1, by omega, fun g => ?_⟩
    obtain ⟨y,d,hy,hd,prog⟩ := hW g
    have term (i : ℕ) (hi : i ≤ k*M) : y+i*d ≤ W ∧ g (y+i*d) = g y :=
      prog ⟨i,by omega⟩
    have hp : 0 < k*M := Nat.mul_pos hk hM
    have hW' : d ≤ W := by simpa using le_trans (Nat.le_add_left (1*d) y) (term 1 hp).1
    by_cases h : ∃ j, 1 ≤ j ∧ j ≤ M ∧ g (a*d*j) = g y
    · obtain ⟨j,hj,hjM,hc⟩ := h
      refine ⟨y,d*j,hy,Nat.mul_pos hd hj,?_,fun i hi => ?_⟩
      · rw [← mul_assoc]
        exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left a hW') hjM) (by omega)
      · rw [show i*(d*j) = i*j*d by ring,← mul_assoc]
        have t := term (i*j) (Nat.mul_le_mul hi hjM)
        exact ⟨t.1.trans (by omega), t.2.trans hc.symm⟩
    -- The multiples avoid the row color. Delete that color and rescale.
    have avoid (j : ℕ) : ∃ v : Fin c, 1 ≤ j → j ≤ M → (g y).succAbove v = g (a*d*j) := by
      by_cases hj : 1 ≤ j ∧ j ≤ M
      · obtain ⟨v,hv⟩ := Fin.exists_succAbove_eq
          (show g (a*d*j) ≠ g y from fun he => h ⟨j,hj.1,hj.2,he⟩)
        exact ⟨v,fun _ _ => hv⟩
      · obtain ⟨v,_⟩ := Fin.exists_succAbove_eq
          (show g (a*d*1) ≠ g y from fun he => h ⟨1,le_rfl,hM,he⟩)
        exact ⟨v,fun l r => (hj ⟨l,r⟩).elim⟩
    choose f hf using avoid
    obtain ⟨u,e,hu,he,hm,row'⟩ := ih f
    have scale (j : ℕ) (hj : j ≤ M) : a*d*j ≤ W + a*W*M + 1 :=
      le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left a hW') hj) (by omega)
    have had := Nat.mul_pos ha hd
    refine ⟨a*d*u,a*d*e,Nat.mul_pos had hu,Nat.mul_pos had he,?_,fun i hi => ?_⟩
    · rw [show a*(a*d*e) = a*d*(a*e) by ring]
      exact scale _ hm
    · rw [show a*d*u+i*(a*d*e) = a*d*(u+i*e) by ring,
        show a*(a*d*e) = a*d*(a*e) by ring]
      obtain ⟨r,s⟩ := row' i hi
      refine ⟨scale _ r, ?_⟩
      rw [← hf _ (by omega) r, ← hf _ (Nat.mul_pos ha he) hm,s]

theorem step (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (_hc : 0 < c) :
    ∃ N : ℕ, ∀ g : ℕ → Fin c, ∃ x y z : ℕ, 1 ≤ x ∧ x ≤ N ∧ 1 ≤ y ∧ y ≤ N ∧
      1 ≤ z ∧ z ≤ N ∧ g x = g y ∧ g y = g z ∧ a*x = a*y+b*z := by
  obtain ⟨N,_,r⟩ := row a b ha hb c
  refine ⟨N,fun g => ?_⟩
  obtain ⟨y,d,hy,hd,hz,t⟩ := r g
  have first := t 0 (by omega)
  simp only [zero_mul,add_zero] at first
  have last := t b le_rfl
  exact ⟨y+b*d,y,a*d,by omega,last.1,hy,first.1,Nat.mul_pos ha hd,hz,
    last.2.trans first.2.symm,first.2,by ring⟩

theorem brauer (k c : ℕ) (hk : 1 ≤ k) (g : ℕ → Fin c) :
    ∃ y d : ℕ, 1 ≤ y ∧ 1 ≤ d ∧ ∀ i < k, g (y+i*d) = g d := by
  obtain ⟨_,_,r⟩ := row 1 k (by decide) hk c
  obtain ⟨y,d,hy,hd,_,t⟩ := r g
  exact ⟨y,d,hy,hd,fun i hi => by simpa using (t i hi.le).2⟩

end Arche.Lessons.Astra.ClaimsRamsey1.Steps
