import Mathlib

namespace Arche.Lessons.Reciprocity.Spheres
open Finset
variable {p : ℕ} [hp : Fact p.Prime]

def circle (c : ZMod p) : ℤ :=
  ∑ x : ZMod p, ∑ y : ZMod p, if x^2 + y^2 = c then 1 else 0

lemma roots (h : p ≠ 2) (a : ℤ) :
    (∑ x : ZMod p, if x^2 = a then (1 : ℤ) else 0) = legendreSym p a + 1 := by
  rw [← legendreSym.card_sqrts p h, ← sum_filter]
  simp

lemma zeroCount (h : p ≠ 2) :
    circle (0 : ZMod p) = p + ((p : ℤ)-1)*legendreSym p (-1) := by
  unfold circle
  rw [sum_comm]
  have fiber (y : ZMod p) :
      (∑ x : ZMod p, if x^2 + y^2 = 0 then (1 : ℤ) else 0) =
      (legendreSym p (-1) + 1) - (if y = 0 then legendreSym p (-1) else 0) := by
    by_cases hy : y = 0
    · simp [hy]
    rw [ite_eq_right hy, sub_zero, ← roots h]
    refine Fintype.sum_equiv (Equiv.mulRight₀ y hy).symm _ _ fun x => ?_
    change (if x^2 + y^2 = 0 then (1 : ℤ) else 0) =
      if (x*y⁻¹)^2 = ((-1 : ℤ) : ZMod p) then 1 else 0
    push_cast
    simp only [← div_eq_mul_inv, div_pow, div_eq_iff (pow_ne_zero 2 hy), neg_one_mul,
      eq_neg_iff_add_eq_zero]
  simp_rw [fiber]
  rw [sum_sub_distrib]
  simp [ZMod.card]
  ring

lemma transport (d : ZMod p) (hd : d ≠ 0) : circle d = circle (1 : ZMod p) := by
  obtain ⟨a,b,hab⟩ := ZMod.sq_add_sq p d
  let f : ZMod p × ZMod p → ZMod p × ZMod p :=
    fun (x,y) => (a*x-b*y,b*x+a*y)
  have inj : Function.Injective f := by
    rintro ⟨x,y⟩ ⟨u,v⟩ h
    obtain ⟨e,g⟩ := Prod.mk.inj h
    apply Prod.ext
    · change x = u
      apply mul_left_cancel₀ hd
      rw [← hab]
      linear_combination a * e + b * g
    · change y = v
      apply mul_left_cancel₀ hd
      rw [← hab]
      linear_combination a * g - b * e
  unfold circle
  symm
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)) _ _ ?_
  rintro ⟨x,y⟩
  change (if x^2+y^2 = 1 then (1 : ℤ) else 0) =
    if (a*x-b*y)^2+(b*x+a*y)^2 = d then 1 else 0
  simp only [show (a*x-b*y)^2+(b*x+a*y)^2 = d*(x^2+y^2) by rw [← hab]; ring,
    mul_eq_left₀ hd]

/-- nt.reciprocity.circle-count.proof. Count zero, transport unit circles, total all fibers. -/
theorem circleCount (h : p ≠ 2) (c : ZMod p) :
    circle c = if c = 0 then p + ((p : ℤ)-1)*legendreSym p (-1)
      else (p : ℤ) - legendreSym p (-1) := by
  by_cases hc : c = 0
  · simp [hc, zeroCount h]
  rw [ite_eq_right hc]
  have total : ∑ d : ZMod p, circle d = (p : ℤ)^2 := by
    unfold circle
    rw [sum_comm]
    simp_rw [show ∀ x : ZMod p, (∑ d : ZMod p, ∑ y : ZMod p,
      if x^2+y^2 = d then (1 : ℤ) else 0) = p from fun x => by
        rw [sum_comm]; simp [ZMod.card]]
    simp [ZMod.card, sq]
  have splitD (d : ZMod p) : circle d = circle c +
      (if d = 0 then circle (0 : ZMod p) - circle c else 0) := by
    split
    · subst d; ring
    · rename_i hn; rw [transport d hn, transport c hc, add_zero]
  rw [sum_congr rfl (fun d _ => splitD d)] at total
  rw [sum_add_distrib] at total
  simp [ZMod.card, zeroCount h] at total
  have hp1 := hp.out.one_lt
  apply mul_left_cancel₀ (show (p : ℤ)-1 ≠ 0 by omega)
  linarith

def sphere (p n : ℕ) [Fact p.Prime] : ℤ :=
  ∑ x : Fin n → ZMod p, if ∑ i, x i ^ 2 = 1 then 1 else 0

lemma peel (n : ℕ) (f : (Fin (n+1) → ZMod p) → ℤ) :
    ∑ x, f x = ∑ a : ZMod p, ∑ x : Fin n → ZMod p, f (Fin.cons a x) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1) => ZMod p)) _ f
    (fun _ => rfl)).symm

lemma recurrence (h : p ≠ 2) (m : ℕ) : sphere p (m+2) =
    ((p : ℤ)-legendreSym p (-1))*p^m + legendreSym p (-1)*p*sphere p m := by
  unfold sphere
  rw [peel]
  simp_rw [peel m]
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  conv_lhs =>
    arg 2; ext; rw [sum_comm]
  rw [sum_comm]
  have fiber (s : ZMod p) :
      (∑ a : ZMod p, ∑ b : ZMod p, if a^2+(b^2+s) = 1 then (1 : ℤ) else 0) =
      ((p : ℤ)-legendreSym p (-1)) + legendreSym p (-1)*p*(if s = 1 then 1 else 0) := by
    simp_rw [← add_assoc, ← eq_sub_iff_add_eq (c := s)]
    change circle (1-s) = _
    simp only [circleCount h, sub_eq_zero, eq_comm (a := (1 : ZMod p))]
    split <;> ring
  simp_rw [fiber]
  rw [sum_add_distrib, ← mul_sum]
  simp [ZMod.card, mul_comm]
  ring

/-- nt.reciprocity.sphere-count.proof. Induction by two starting with the roots of unity of order dividing two. -/
theorem sphereCount (h : p ≠ 2) (n : ℕ) (hn : Odd n) :
    sphere p n = (p : ℤ)^(n-1) + (legendreSym p (-1)*p)^((n-1)/2) := by
  obtain ⟨k,rfl⟩ := hn
  rw [show 2*k+1-1 = 2*k by omega, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  induction k with
  | zero =>
    unfold sphere
    rw [show 2*0+1 = 0+1 by decide, peel 0]
    simpa [Fin.sum_univ_succ] using roots h 1
  | succ k ih =>
    rw [show 2*(k+1)+1 = 2*k+1+2 by omega, recurrence h, ih, pow_succ,
      show 2*(k+1) = 2*k+2 by omega, pow_add, pow_succ]
    ring
end Arche.Lessons.Reciprocity.Spheres
