import Arche.Lessons.Astra.ModFirstSmallGapsAlgebra2.Shared

namespace Arche.Lessons.Astra.ModFirstSmallGapsAlgebra2.Digits
noncomputable section
open _root_.Set Function Module
open Arche.Lessons.Astra.ModFirstSmallGapsAlgebra2.Shared
open scoped Classical

variable {m : ℕ}

def address : Word m → ℕ → ℕ
  | [], j => j
  | i :: a, j => m * address a j + i

lemma digits (a : Word m) (j : ℕ) :
    address a j = m^a.length*j + address a 0 := by
  induction a with
  | nil => simp [address]
  | cons i a h =>
    simp only [address,List.length_cons,Nat.pow_succ']
    rw [h]; ring

lemma bound (a : Word m) : address a 0 < m^a.length := by
  induction a with
  | nil => simp [address]
  | cons i a h =>
    simp only [address,List.length_cons,Nat.pow_succ']
    have w := Nat.mul_le_mul_left m h
    exact lt_of_lt_of_le (Nat.add_lt_add_left i.isLt (m*address a 0))
        (show m*address a 0 + m ≤ m*m^a.length by simpa [Nat.mul_succ] using w)

lemma separate {a b : Word m} (l : a.length = b.length)
    (v : address a 0 = address b 0) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons i a ih =>
    cases b with
    | nil => simp at l
    | cons j b =>
      simp only [address] at v
      have t := congrArg (· % m) v
      simp only [Nat.mul_add_mod,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] at t
      obtain rfl := Fin.ext t
      exact congrArg (List.cons i) (ih (Nat.succ.inj l)
        (Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt i.isLt) (Nat.add_right_cancel v)))

lemma insert (a : Word m) (j : ℕ) :
    (ins a : E m) (e m j) = e m (address a j) := by
  induction a with
  | nil => rfl
  | cons i a ih => rw [ins,Subring.coe_mul,mul_apply_eq_comp,ih,coe_S,s_apply,address]

lemma erase (a : Word m) (j : ℕ) :
    (del a : E m) (e m (address a j)) = e m j := by
  induction a with
  | nil => rfl
  | cons i a ih =>
    rw [del,Subring.coe_mul,mul_apply_eq_comp,coe_P,address,p_apply,
      Nat.mul_add_mod,Nat.mod_eq_of_lt i.isLt,ite_eq_left rfl,
      Nat.mul_add_div (Nat.zero_lt_of_lt i.isLt),Nat.div_eq_of_lt i.isLt,add_zero,ih]

lemma support (a : Word m) (n : ℕ) :
    (del a : E m) (e m n) = 0 ∨ ∃ j, n = address a j := by
  induction a generalizing n with
  | nil => exact .inr ⟨n,rfl⟩
  | cons i a ih =>
    rw [del,Subring.coe_mul,mul_apply_eq_comp,coe_P,p_apply]
    split_ifs with h
    · rcases ih (n/m) with z|⟨j,v⟩
      · exact .inl z
      · exact .inr ⟨j,by rw [address,← h,← v,Nat.div_add_mod]⟩
    · exact .inl (map_zero _)

lemma on_address (a b : Word m) (j : ℕ) :
    (term a b : E m) (e m (address b j)) = e m (address a j) := by
  rw [term,Subring.coe_mul,mul_apply_eq_comp,erase,insert]

lemma off_address (a b : Word m) {n : ℕ} (h : ¬∃ j, n = address b j) :
    (term a b : E m) (e m n) = 0 := by
  rw [term,Subring.coe_mul,mul_apply_eq_comp,(support b n).resolve_right h,map_zero]

theorem diagonal (a b : Word m) (n : ℕ) :
    entry (term a b) n =
      if ∃ j, n = address b j ∧ n = address a j then (1:K m) else 0 := by
  unfold entry
  by_cases h : ∃ j, n = address b j
  · obtain ⟨j,rfl⟩ := h
    rw [on_address,Basis.repr_self,Finsupp.single_apply]
    have eq : (∃ i, address b j = address b i ∧ address b j = address a i) ↔
        address b j = address a j := by
      refine ⟨fun ⟨i,u,v⟩ => ?_,fun v => ⟨j,rfl,v⟩⟩
      rw [digits b j,digits b i] at u
      rw [v,Nat.eq_of_mul_eq_mul_left (lt_of_le_of_lt (Nat.zero_le _) (bound b))
        (Nat.add_right_cancel u)]
    simp only [eq]
  · rw [off_address a b h,map_zero,zero_apply,ite_eq_right]
    exact fun ⟨j,w,_⟩ => h ⟨j,w⟩
end
end Arche.Lessons.Astra.ModFirstSmallGapsAlgebra2.Digits
