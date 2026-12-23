import Mathlib

namespace Arche.Lessons.CountingAlgebra.MacWilliams
open Finset
noncomputable section
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}

def weight (x : Fin n → F) := #{i | x i ≠ 0}
def term (s t : ℂ) (x : Fin n → F) := s^(n-weight x) * t^weight x

omit [Fintype F] in
private lemma splitTerm (s t : ℂ) (x : Fin n → F) :
    term s t x = ∏ i, if x i = 0 then s else t := by
  have h := card_filter_add_card_filter_not (s := univ) (fun i => x i = 0)
  rw [card_univ, Fintype.card_fin] at h
  change #{i | x i = 0} + #{i | x i ≠ 0} = n at h
  rw [prod_ite, prod_const, prod_const, term, weight,
    show n - #{i | x i ≠ 0} = #{i | x i = 0} by omega]

private lemma factor (ψ : AddChar F ℂ) (hp : ψ.IsPrimitive) (s t : ℂ) (a : F) :
    (∑ u, ψ (u*a) * (if u = 0 then s else t)) =
      if a = 0 then s + (Fintype.card F - (1:ℂ))*t else s-t := by
  calc
    _ = ∑ u, ((if u = 0 then s-t else 0) + ψ (u*a)*t) := by
      apply sum_congr rfl
      intro u _
      by_cases h : u = 0 <;> simp [h]
    _ = _ := by
      rw [sum_add_distrib, ← sum_mul, AddChar.sum_mulShift a hp]
      split <;> simp; ring

private lemma characterSum (ψ : AddChar F ℂ) (hp : ψ.IsPrimitive)
    (x : Fin n → F) (s t : ℂ) :
    (∑ y : Fin n → F, ψ (∑ i, y i*x i) * term s t y) =
      term (s+(Fintype.card F-(1:ℂ))*t) (s-t) x := by
  have add (y : Fin n → F) (U : Finset (Fin n)) :
      ψ (∑ i ∈ U, y i*x i) = ∏ i ∈ U, ψ (y i*x i) := by
    induction U using Finset.induction_on with
    | empty => simp
    | @insert a U ha ih => simp [ha, AddChar.map_add_eq_mul, ih]
  simp_rw [add, splitTerm, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i u => ψ (u*x i) * (if u = 0 then s else t))]
  simp_rw [factor ψ hp]

variable (C : Submodule F (Fin n → F)) [Fintype C]
def perp (y : Fin n → F) := ∀ x : C, ∑ i, y i*x.val i = 0

omit [Fintype F] [DecidableEq F] in
private lemma orthogonal (ψ : AddChar F ℂ) (hψ : ψ 1 ≠ 1)
    (y : Fin n → F) [Decidable (perp C y)] :
    (∑ x : C, ψ (∑ i, y i*x.val i)) = if perp C y then (Fintype.card C : ℂ) else (0:ℂ) := by
  split
  next h => simp [show ∀ x : C, ∑ i, y i*x.val i = 0 from h]
  next h =>
    unfold perp at h
    push Not at h
    obtain ⟨x,hx⟩ := h
    let d := ∑ i, y i*x.val i
    let z : C := d⁻¹ • x
    have hz : ∑ i, y i*z.val i = 1 := by
      simp only [z, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm (y _),
        ← mul_sum]
      exact inv_mul_cancel₀ hx
    let f (w : C) := ψ (∑ i, y i*w.val i)
    have shift : ∀ w : C, f (z+w) = ψ 1 * f w := by
      intro w
      simp only [f, Submodule.coe_add, Pi.add_apply, mul_add, sum_add_distrib, hz,
        AddChar.map_add_eq_mul]
    have eq := Equiv.sum_comp (Equiv.addLeft z) f
    change (∑ w, f (z+w)) = ∑ w, f w at eq
    simp_rw [shift, ← mul_sum] at eq
    exact (mul_eq_zero.mp (show (ψ 1-1) * (∑ w, f w) = 0 by rw [sub_mul,eq,one_mul,sub_self])).resolve_left
      (sub_ne_zero.mpr hψ)

/-- comb.algebraic.macwilliams.proof. Character orthogonality and the product transform. -/
theorem identity (s t : ℂ) [DecidablePred (perp C)] :
    (∑ y with perp C y, term s t y) =
      1 / (Fintype.card C : ℂ) *
        ∑ x : C, term (s+(Fintype.card F-(1:ℂ))*t) (s-t) x.val := by
  obtain ⟨ψ,hψ⟩ := AddChar.exists_apply_ne_zero.mpr (one_ne_zero : (1:F) ≠ 0)
  have hp := AddChar.IsPrimitive.of_ne_one (show ψ ≠ 1 by intro e; exact hψ (by rw [e]; rfl))
  simp_rw [← characterSum ψ hp]
  rw [sum_comm]
  simp_rw [← sum_mul, orthogonal C ψ hψ, ite_mul, zero_mul]
  rw [← sum_filter, ← mul_sum, ← mul_assoc, one_div, inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_mul]

end
end Arche.Lessons.CountingAlgebra.MacWilliams
