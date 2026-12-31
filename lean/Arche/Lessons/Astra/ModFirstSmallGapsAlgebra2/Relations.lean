import Arche.Lessons.Astra.ModFirstSmallGapsAlgebra2.Shared

namespace Arche.Lessons.Astra.ModFirstSmallGapsAlgebra2.Relations
noncomputable section
open _root_.Set Function Module
open Arche.Lessons.Astra.ModFirstSmallGapsAlgebra2.Shared


variable {m : ℕ}

theorem pi_sj (i j : Fin m) : P i * S j = if i = j then 1 else 0 := by
  apply Subtype.ext
  apply (e m).ext
  intro n
  have pos : 0 < m := Nat.zero_lt_of_lt i.isLt
  simp only [Subring.coe_mul,coe_P,coe_S,mul_apply_eq_comp,s_apply,p_apply,
    Nat.mul_add_mod,Nat.mod_eq_of_lt j.isLt,Nat.mul_add_div pos,Nat.div_eq_of_lt j.isLt,
    add_zero,← Fin.ext_iff]
  split_ifs with h k k
  · rfl
  · exact (k h.symm).elim
  · exact (h k.symm).elim
  · rfl

theorem projection (i : Fin m) (n : ℕ) :
    ((S i * P i : R m) : E m) (e m n) = if n%m = (i:ℕ) then e m n else 0 := by
  rw [Subring.coe_mul,coe_S,coe_P,mul_apply_eq_comp,p_apply]
  split_ifs with h
  · rw [s_apply,← h,Nat.div_add_mod]
  · exact map_zero _

theorem resolution (hm : 3 ≤ m) : ∑ i : Fin m, S i * P i = 1 := by
  apply Subtype.ext
  change (R m).subtype (∑ i : Fin m, S i * P i) = (1:E m)
  rw [map_sum]
  apply (e m).ext
  intro n
  rw [LinearMap.sum_apply,one_apply_eq_self]
  let r : Fin m := ⟨n%m,Nat.mod_lt _ (by omega)⟩
  rw [Finset.sum_eq_single r]
  · exact (projection r n).trans (ite_eq_left rfl)
  · intro j _ hj
    exact (projection j n).trans (ite_eq_right fun e => hj (Fin.ext e.symm))
  · simp
end
end Arche.Lessons.Astra.ModFirstSmallGapsAlgebra2.Relations
