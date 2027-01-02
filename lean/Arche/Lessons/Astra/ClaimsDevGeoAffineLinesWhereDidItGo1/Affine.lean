import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevGeoAffineLinesWhereDidItGo1.Affine

open Equiv
abbrev V := ZMod 2 × ZMod 2

set_option synthInstance.maxSize 4096 in
lemma affine (σ : Perm V) : ∃ A : V ≃ₗ[ZMod 2] V, ∃ b : V, ∀ x, σ x = A x + b := by
  let f : Perm V := σ.trans (Equiv.subRight (σ 0))
  have zero : f 0 = 0 := sub_self _
  have nz (x : V) (h : x ≠ 0) : f x ≠ 0 := fun e => h (f.injective (e.trans zero.symm))
  have add (x y : V) : f (x+y) = f x + f y := by
    by_cases hx : x = 0
    · simp [hx,zero]
    by_cases hy : y = 0
    · simp [hy,zero]
    have twice : ∀ t : V, t+t = 0 := by decide
    by_cases h : x = y
    · rw [h,twice,twice,zero]
    have third : ∀ a b c : V, a ≠ 0 → b ≠ 0 → a ≠ b →
        (c = a+b ↔ c ≠ 0 ∧ c ≠ a ∧ c ≠ b) := by decide
    obtain ⟨hn,ha,hb⟩ := (third x y (x+y) hx hy h).mp rfl
    exact (third _ _ _ (nz x hx) (nz y hy) (f.injective.ne h)).mpr
      ⟨nz _ hn,f.injective.ne ha,f.injective.ne hb⟩
  have smul (a : ZMod 2) (x : V) : f (a • x) = a • f x := by
    rcases (show ∀ t : ZMod 2, t = 0 ∨ t = 1 by decide) a with rfl|rfl <;> simp [zero]
  let A : V ≃ₗ[ZMod 2] V := { f with map_add' := add, map_smul' := smul }
  exact ⟨A,σ 0,fun x => (sub_add_cancel (σ x) (σ 0)).symm⟩

def translations : Subgroup (Perm V) where
  carrier := {σ | ∃ b : V, ∀ x, σ x = x + b}
  one_mem' := ⟨0,fun x => (add_zero x).symm⟩
  mul_mem' := by
    rintro σ τ ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨b+a,fun x => by rw [Perm.mul_apply,ha,hb,add_assoc]⟩
  inv_mem' := by
    rintro σ ⟨a,ha⟩
    refine ⟨-a,fun x => σ.injective ?_⟩
    rw [show σ (σ⁻¹ x) = x from σ.apply_symm_apply x,ha,add_assoc,neg_add_cancel,add_zero]

lemma normal : translations.Normal := by
  constructor
  rintro τ ⟨b,hb⟩ σ
  obtain ⟨A,c,h⟩ := affine σ
  refine ⟨A b,fun x => ?_⟩
  rw [Perm.mul_apply,Perm.mul_apply,hb,h,map_add,add_right_comm,← h,show σ (σ⁻¹ x) = x from σ.apply_symm_apply x]

lemma regular : ∀ x y : V, ∃! g : translations, g.val x = y := by
  intro x y
  refine ⟨⟨Equiv.addRight (y-x),y-x,fun _ => rfl⟩,by change x + (y-x) = y;abel,?_⟩
  rintro ⟨σ,b,hb⟩ e
  change σ x = y at e
  rw [hb] at e
  apply Subtype.ext
  apply Equiv.ext
  intro z
  change σ z = z + (y-x)
  rw [hb,← e]
  abel

theorem exclude (n : ℕ) (hn : 5 ≤ n) (N : Subgroup (Equiv.Perm (Fin n))) (hN : N.Normal) :
    ¬ (∀ x y : Fin n, ∃! g : N, g.val x = y) := by
  intro reg
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let c : Fin n := ⟨2,by omega⟩
  let d : Fin n := ⟨3,by omega⟩
  have ab : a ≠ b := by simp [a,b]
  have ac : a ≠ c := by simp [a,c]
  have bc : b ≠ c := by simp [b,c]
  have da : d ≠ a := by simp [a,d]
  have db : d ≠ b := by simp [b,d]
  have dc : d ≠ c := by simp [c,d]
  obtain ⟨g,hg,_⟩ := reg a b
  have nt : Nontrivial N := ⟨g,1,fun e => ab (by rw [e] at hg; exact hg)⟩
  have le : alternatingGroup (Fin n) ≤ N :=
    Perm.alternatingGroup_le_of_normal (by rwa [Nat.card_fin]) nt
  let t : N := ⟨swap a b * swap b c, le (by
    rw [Perm.mem_alternatingGroup,map_mul,Perm.sign_swap ab,Perm.sign_swap bc]
    decide)⟩
  have fix : t.val d = d := by
    simp [t,swap_apply_of_ne_of_ne db dc,swap_apply_of_ne_of_ne da db]
  have move : t.val a = b := by simp [t,swap_apply_of_ne_of_ne ab ac]
  have e : t = 1 := (reg d d).unique fix rfl
  rw [e] at move
  exact ab move

theorem certificate :
    (∀ σ : Perm V, ∃ A : V ≃ₗ[ZMod 2] V, ∃ b : V, ∀ x, σ x = A x + b) ∧
    translations.Normal ∧ (∀ x y : V, ∃! g : translations, g.val x = y) ∧
    (∀ n : ℕ, 5 ≤ n → ∀ N : Subgroup (Perm (Fin n)), N.Normal →
      ¬ (∀ x y : Fin n, ∃! g : N, g.val x = y)) :=
  ⟨affine,normal,regular,exclude⟩

end Arche.Lessons.Astra.ClaimsDevGeoAffineLinesWhereDidItGo1.Affine
