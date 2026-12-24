import Mathlib
noncomputable section
open Finset ComplexConjugate
namespace Arche.Lessons.FiniteFourier.Energy
open scoped Classical
variable {G : Type*} [AddCommGroup G] [Fintype G]

def ft (A : Finset G) (χ : AddChar G ℂ) := ∑ x ∈ A, conj (χ x)

omit [Fintype G] in
lemma trivialTerm (A : Finset G) : ft A 1 = #A := by simp [ft]

lemma parseval (u : G → ℕ) :
    ∑ χ : AddChar G ℂ, ‖∑ x, (u x : ℂ) * conj (χ x)‖^2 =
      (Fintype.card G : ℝ) * ∑ x, (u x : ℝ)^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,
    Complex.sq_norm,← Complex.mul_conj,map_sum,map_mul,map_natCast,
    starRingEnd_self_apply,Complex.ofReal_pow]
  simp_rw [sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  have e (y : G) (χ : AddChar G ℂ) :
      u x * conj (χ x) * (u y * χ y) = (u x : ℂ)*u y*χ (-x+y) := by
    rw [AddChar.map_add_eq_mul,AddChar.map_neg_eq_conj]; ring
  simp_rw [e,← mul_sum,AddChar.sum_apply_eq_ite]
  simp [neg_add_eq_zero,sq,mul_comm]

def total (q : G × G) := q.1 + q.2
def pairs (A : Finset G) := A ×ˢ A
def r (A : Finset G) (x : G) := #{q ∈ pairs A | total q = x}
def E (A : Finset G) := #{q ∈ pairs A ×ˢ pairs A | total q.1 = total q.2}

lemma collisions (A : Finset G) : E A = ∑ x, r A x ^ 2 := by
  have h : E A = ∑ q ∈ pairs A, r A (total q) := by
    simp only [E,r,card_filter,sum_product,eq_comm]
  rw [h,← sum_fiberwise_of_maps_to (g := total) (t := univ) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro x _
  rw [sum_congr rfl (g := fun _ => r A x) (fun q hq => congrArg (r A) (mem_filter.mp hq).2)]
  simp [r,sq]

lemma fourth (A : Finset G) :
    ∑ χ, ‖ft A χ‖^4 = (Fintype.card G : ℝ) * E A := by
  rw [collisions]
  have conv (χ : AddChar G ℂ) : ∑ x, (r A x : ℂ) * conj (χ x) = ft A χ ^ 2 := by
    have e : ∑ q ∈ pairs A, conj (χ (total q)) = ft A χ ^ 2 := by
      unfold ft
      rw [sq,sum_mul]
      simp [pairs,total,sum_product,mul_sum,AddChar.map_add_eq_mul]
    rw [← e,← sum_fiberwise_of_maps_to (g := total) (t := univ) (fun _ _ => mem_univ _)]
    apply sum_congr rfl
    intro x _
    rw [sum_congr rfl (g := fun _ => conj (χ x)) (fun q hq => by
      rw [(mem_filter.mp hq).2])]
    simp [r]
  have h := parseval (r A)
  simp_rw [conv,norm_pow,← pow_mul] at h
  push_cast
  exact h

lemma inversion (A : Finset G) (x : G) :
    ∑ χ, ft A χ * χ x = if x ∈ A then (Fintype.card G : ℂ) else 0 := by
  unfold ft
  simp_rw [sum_mul,← AddChar.map_neg_eq_conj,← AddChar.map_add_eq_mul]
  rw [sum_comm]
  simp [AddChar.sum_apply_eq_ite,neg_add_eq_zero]

/-- x.ana.finfourier.energy.solution -/
theorem energy (A : Finset G) :
    (E A : ℝ) = (∑ χ, ‖ft A χ‖^4) / Fintype.card G ∧
    (#A : ℝ)^4 / Fintype.card G ≤ E A ∧
    ((E A : ℝ) = (#A : ℝ)^4 / Fintype.card G → A = ∅ ∨ A = univ) := by
  have identity := fourth A
  have pos : (0 : ℝ) < Fintype.card G := by positivity
  have rem : ∑ χ ∈ univ.erase 1, ‖ft A χ‖^4 =
      (Fintype.card G : ℝ) * E A - (#A : ℝ)^4 := by
    rw [sum_erase_eq_sub (mem_univ _),identity,trivialTerm,Complex.norm_natCast]
  refine ⟨by rw [identity,mul_div_cancel_left₀ _ pos.ne'],?_,?_⟩
  · rw [div_le_iff₀ pos,mul_comm]
    exact sub_nonneg.mp (rem ▸ (show 0 ≤ ∑ χ ∈ univ.erase 1, ‖ft A χ‖^4 from
      sum_nonneg fun _ _ => by positivity))
  intro eq
  have zero : ∑ χ ∈ univ.erase 1, ‖ft A χ‖^4 = 0 := by
    rw [rem,eq,mul_div_cancel₀ _ pos.ne',sub_self]
  have vanish (χ : AddChar G ℂ) (ne : χ ≠ 1) : ft A χ = 0 := by
    have := (sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)).mp zero χ
      (mem_erase.mpr ⟨ne,mem_univ _⟩)
    simpa using this
  have constant (x : G) : (if x ∈ A then (Fintype.card G : ℂ) else 0) = #A := by
    rw [← inversion,sum_eq_single_of_mem 1 (mem_univ _)]
    · simp [trivialTerm]
    intro χ _ ne
    rw [vanish χ ne,zero_mul]
  by_cases empty : A = ∅
  · exact Or.inl empty
  right
  apply eq_univ_of_forall
  intro x
  by_contra hx
  have := constant x
  rw [ite_eq_right hx] at this
  exact (Nat.cast_ne_zero.mpr (card_ne_zero.mpr (ne_empty_iff_nonempty.mp empty))) this.symm


