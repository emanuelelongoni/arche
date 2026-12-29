import Arche.Lessons.Astra.ModFirstSmallGapsAlgebra2.Trace

namespace Arche.Lessons.Astra.ModFirstSmallGapsAlgebra2.Obstruction
noncomputable section
open _root_.Set Function Module
open Arche.Lessons.Astra.ModFirstSmallGapsAlgebra2.Shared


variable {m n : ℕ}

section Coefficients
variable {A : Type*} [Ring A]

/-- Recover the coefficients by comparing the coordinates of b j and
b j • 1. Scalars act on the left even when A is not commutative. -/
theorem coefficients (b : Basis (Fin n) A A) :
    (∑ i, b.repr 1 i * b i) = 1 ∧
    ∀ j i, b j * b.repr 1 i = if j = i then 1 else 0 := by
  refine ⟨b.sum_repr 1,fun j i => ?_⟩
  have v := map_smul (b.coord i) (b j) (1 : A)
  rw [smul_eq_mul,mul_one,smul_eq_mul,Basis.coord_apply,
    Basis.repr_self_apply,Basis.coord_apply] at v
  exact v.symm

theorem size_constraint {B : Type*} [AddCommMonoid B] (t : A →+ B)
    (rot : ∀ x y, t (x*y) = t (y*x)) (b : Basis (Fin n) A A) :
    t 1 = n • t 1 := by
  obtain ⟨eq,u⟩ := coefficients b
  calc
    t 1 = t (∑ i, b.repr 1 i * b i) := congrArg t eq.symm
    _ = ∑ i, t (b.repr 1 i * b i) := map_sum _ _ _
    _ = ∑ _i : Fin n, t 1 := Finset.sum_congr rfl fun i _ => by
      rw [rot,u i i,ite_eq_left rfl]
    _ = n • t 1 := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin]

end Coefficients

lemma not_zero (hm : 3 ≤ m) : (1 : R m) ≠ 0 := by
  intro e
  have u := Trace.identity hm
  rw [e,map_zero] at u
  exact one_ne hm u.symm

lemma noncommuting (hm : 3 ≤ m) :
    ∃ x y : R m, x*y ≠ y*x := by
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin m := ⟨1,by omega⟩
  have ne : i ≠ j := by intro e; exact Nat.zero_ne_one (congrArg Fin.val e)
  refine ⟨P i,S i,fun eq => ?_⟩
  have z := congrArg (· * S j) eq
  rw [Relations.pi_sj,ite_eq_left rfl,one_mul,mul_assoc,Relations.pi_sj,
      ite_eq_right ne,mul_zero] at z
  have v := Relations.pi_sj j j
  rw [z,mul_zero,ite_eq_left rfl] at v
  exact not_zero hm v.symm

lemma positive (hm : 3 ≤ m) (b : Basis (Fin n) (R m) (R m)) : 1 ≤ n := by
  by_contra v
  obtain rfl : n = 0 := by omega
  have h := (coefficients b).1
  simp only [Finset.univ_eq_empty,Finset.sum_empty] at h
  exact not_zero hm h.symm

theorem necessary (hm : 3 ≤ m) (h : HasSize m n) : 1 ≤ n ∧ n ≡ 1 [MOD m-1] := by
  obtain ⟨b⟩ := h
  have w := size_constraint (Trace.τ hm) (Trace.cyclic hm) b
  rw [Trace.identity,nsmul_eq_mul,mul_one] at w
  refine ⟨positive hm b,(ZMod.natCast_eq_natCast_iff n 1 (m-1)).mp ?_⟩
  rw [Nat.cast_one]
  exact w.symm

theorem forced_modulus (hm : 3 ≤ m) {B : Type*} [AddCommMonoid B]
    (t : R m →+ B) (rot : ∀ x y, t (x*y) = t (y*x)) : t 1 = m • t 1 := by
  calc
    t 1 = t (∑ i : Fin m, S i * P i) := congrArg t (Relations.resolution hm).symm
    _ = ∑ i : Fin m, t (S i * P i) := map_sum _ _ _
    _ = ∑ _i : Fin m, t 1 := Finset.sum_congr rfl fun i _ => by
      rw [rot,Relations.pi_sj,ite_eq_left rfl]
    _ = m • t 1 := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin]
end
end Arche.Lessons.Astra.ModFirstSmallGapsAlgebra2.Obstruction
