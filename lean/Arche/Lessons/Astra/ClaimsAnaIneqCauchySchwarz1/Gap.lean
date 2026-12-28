import Mathlib
namespace Arche.Lessons.Astra.ClaimsAnaIneqCauchySchwarz1.Gap
open Finset
noncomputable section

variable {K : Type} [CommRing K] {n : ℕ}

def product (a b : Fin n → K) := (∑ i, a i ^ 2) * (∑ j, b j ^ 2)
def square (a b : Fin n → K) := (∑ i, a i * b i) ^ 2
def term (a b : Fin n → K) (i j : Fin n) :=
  if i < j then (a i * b j - a j * b i)^2 else 0
def pairs (a b : Fin n → K) := ∑ i, ∑ j, term a b i j

theorem theGap :
    let a : Fin 3 → ℝ := ![1,2,3]
    let b : Fin 3 → ℝ := ![1,1,1]
    product a b = 14 * 3 ∧ square a b = 6^2 ∧
    product a b - square a b = pairs a b ∧
    pairs a b = (1-2)^2 + (1-3)^2 + (2-3)^2 ∧ pairs a b = 6 := by
  norm_num [product,square,pairs,term,Fin.sum_univ_three]

/-- Add both triangles of the table and expand the square at each entry. -/
lemma double (a b : Fin n → K) :
    2 * pairs a b = 2 * (product a b - square a b) := by
  have e (i j) : term a b i j + term a b j i =
      a i^2*b j^2 + b i^2*a j^2 - 2*(a i*b i)*(a j*b j) := by
    rcases lt_trichotomy i j with h|rfl|h
    · simp [term,h,h.not_gt]; ring
    · simp [term]; ring
    · simp [term,h,h.not_gt]; ring
  unfold pairs
  rw [two_mul]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  simp_rw [← sum_add_distrib,e]
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul,product,square]
  ring

/-- Even compatibility with translations alone rules out any strict total order. -/
def Compatible (r : ZMod 7 → ZMod 7 → Prop) :=
  (∀ x, ¬r x x) ∧ (∀ x y z, r x y → r y z → r x z) ∧
  (∀ x y, x ≠ y → r x y ∨ r y x) ∧ (∀ x y z, r x y → r (x+z) (y+z))

lemma noOrder : ¬ ∃ r, Compatible r := by
  rintro ⟨r,irr,tr,tot,add⟩
  have ex : ∃ a : ZMod 7, r 0 a := by
    rcases tot 0 1 (by decide) with h|h
    · exact ⟨1,h⟩
    exact ⟨-1,by simpa using add 1 0 (-1) h⟩
  obtain ⟨a,ha⟩ := ex
  have pos (m : ℕ) : r 0 ((m+1) • a) := by
    induction m with
    | zero => simpa
    | succ m ih =>
      rw [succ_nsmul]
      exact tr _ _ _ ha (by simpa using add _ _ a ih)
  have e : (7 : ℕ) • a = 0 := by rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  have h : r 0 ((7 : ℕ) • a) := pos 6
  rw [e] at h
  exact irr _ h

theorem moduloSeven :
    (∀ n : ℕ, ∀ a b : Fin n → ZMod 7, product a b - square a b = pairs a b) ∧
    (¬ ∃ r, Compatible r) ∧
    (let a : Fin 3 → ZMod 7 := ![1,2,3]
     let b : Fin 3 → ZMod 7 := ![1,1,1]
     (product a b).val < (square a b).val ∧ (∑ i, a i^2) = 0 ∧ ∀ i, a i^2 ≠ 0) := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  refine ⟨fun _ a b => mul_left_cancel₀ (by decide : (2 : ZMod 7) ≠ 0) (double a b).symm,
    noOrder,?_⟩
  decide +kernel

end
end Arche.Lessons.Astra.ClaimsAnaIneqCauchySchwarz1.Gap
