import Arche.Lessons.Astra.NilpotentCommutatorCalculus1.Shared

namespace Arche.Lessons.Astra.NilpotentCommutatorCalculus1.Conjugate

open Subgroup
open scoped commutatorElement

/-
The text uses right conjugation u^v = v⁻¹ u v and [u,v] = u⁻¹ v⁻¹ u v.
Thus [u,v] is Mathlib's ⁅u⁻¹,v⁻¹⁆. The generated subgroups agree since
inversion permutes each subgroup. The final generator [h⁻¹,l⁻¹] is ⁅h,l⁆.
-/
theorem trivialCase {G : Type*} [Group G] (H K L : Subgroup G)
    (h : ⁅⁅H,K⁆,L⁆ = ⊥) (k : ⁅⁅K,L⁆,H⁆ = ⊥) : ⁅⁅L,H⁆,K⁆ = ⊥ := by
  rw [commutator_comm L H,commutator_eq_bot_iff_le_centralizer,commutator_le]
  intro u hu w hw
  rw [mem_centralizer_iff]
  intro v hv
  let a := ⁅v⁻¹,u⁻¹⁆
  let b := ⁅v⁻¹,w⁻¹⁆
  have ha : a ∈ ⁅H,K⁆ := commutator_comm_le K H
    (commutator_mem_commutator (K.inv_mem hv) (H.inv_mem hu))
  have hb : b ∈ ⁅K,L⁆ := commutator_mem_commutator (K.inv_mem hv) (L.inv_mem hw)
  have wa : w*a = a*w :=
    mem_centralizer_iff.mp (commutator_eq_bot_iff_le_centralizer.mp h ha) w hw
  have central : ⁅K,L⁆ ≤ centralizer H := commutator_eq_bot_iff_le_centralizer.mp k
  have ub : u*b = b*u := mem_centralizer_iff.mp (central hb) u hu
  have vu : u⁻¹*v*u = v*a := by simp only [a,commutatorElement_def,inv_inv]; group
  have vw : w⁻¹*v*w = v*b := by simp only [b,commutatorElement_def,inv_inv]; group
  have uw : (u*w)⁻¹*v*(u*w) = v*b*a := by
    calc
      _ = w⁻¹*(u⁻¹*v*u)*w := by group
      _ = w⁻¹*v*w*a := by rw [vu,mul_assoc,mul_assoc v,← wa]; group
      _ = _ := by rw [vw]
  have wu : (w*u)⁻¹*v*(w*u) = v*a*b := by
    calc
      _ = u⁻¹*(w⁻¹*v*w)*u := by group
      _ = u⁻¹*v*u*b := by rw [vw,mul_assoc,mul_assoc v,← ub]; group
      _ = _ := by rw [vu]
  -- Conjugate b successively by v⁻¹, u⁻¹, v and u.
  have hb' : v*b*v⁻¹ ∈ ⁅K,L⁆ :=
    (mem_normalizer_iff.mp (normalizer_commutator_ge_left K L hv) b).mp hb
  have fix : u*(v*b*v⁻¹)*u⁻¹ = v*b*v⁻¹ :=
    mul_inv_eq_iff_eq_mul.mpr (mem_centralizer_iff.mp (central hb') u hu)
  have ba : b*a = a*b := by
    have eq : a⁻¹*b*a = b := by
      calc
        _ = u⁻¹*(v⁻¹*(u*(v*b*v⁻¹)*u⁻¹)*v)*u := by
          simp only [a,commutatorElement_def,inv_inv]; group
        _ = u⁻¹*b*u := by rw [fix]; group
        _ = b := by rw [mul_assoc,← ub]; group
    exact inv_mul_eq_iff_eq_mul.mp (by rw [← mul_assoc]; exact eq)
  have same : (u*w)⁻¹*v*(u*w) = (w*u)⁻¹*v*(w*u) := by
    rw [uw,wu,mul_assoc,ba,mul_assoc]
  have last := congrArg (fun z => (w*u)*z*(w*u)⁻¹) same
  have fixed : ⁅u,w⁆⁻¹*v*⁅u,w⁆ = v := by
    calc
      _ = (w*u)*((u*w)⁻¹*v*(u*w))*(w*u)⁻¹ := by rw [commutatorElement_def]; group
      _ = (w*u)*((w*u)⁻¹*v*(w*u))*(w*u)⁻¹ := last
      _ = v := by group
  exact inv_mul_eq_iff_eq_mul.mp (by rw [← mul_assoc]; exact fixed)

theorem certificate (A : Type*) [Group A] : Arche.Lessons.Astra.NilpotentCommutatorCalculus1.Shared.Claim A :=
  Arche.Lessons.Astra.NilpotentCommutatorCalculus1.Shared.conclude (@trivialCase) A

end Arche.Lessons.Astra.NilpotentCommutatorCalculus1.Conjugate

