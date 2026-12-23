import Mathlib
noncomputable section
open Finset ComplexConjugate
namespace Arche.Lessons.FiniteFourier.ThreeTerms
open scoped Classical
variable {G : Type*} [AddCommGroup G] [Fintype G]

def ft (A : Finset G) (χ : AddChar G ℂ) := ∑ x ∈ A, conj (χ x)

omit [Fintype G] in
lemma trivialTerm (A : Finset G) : ft A 1 = #A := by simp [ft]

lemma parseval {ι : Type*} (S : Finset ι) (u : ι → G) :
    ∑ χ : AddChar G ℂ, ‖∑ x ∈ S, conj (χ (u x))‖^2 =
      (Fintype.card G : ℝ) * ∑ x ∈ S, ∑ y ∈ S, if u x = u y then (1 : ℝ) else 0 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,
    Complex.sq_norm,← Complex.mul_conj,map_sum,
    sum_mul,mul_sum,← AddChar.map_neg_eq_conj,← AddChar.map_add_eq_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  simp [AddChar.sum_apply_eq_ite,neg_add_eq_zero,eq_comm]
  exact sum_congr rfl fun y _ => by split <;> simp_all

def T (A : Finset G) := #{q : G × G | q.1 ∈ A ∧ q.1+q.2 ∈ A ∧ q.1+(q.2+q.2) ∈ A}

lemma count (A : Finset G) :
    (T A : ℂ) = ∑ x ∈ A, ∑ z ∈ A, ∑ y ∈ A, if x+z = y+y then (1 : ℂ) else 0 := by
  unfold T
  rw [card_filter,Fintype.sum_prod_type]
  push_cast
  rw [← sum_filter_of_ne (p := fun x => x ∈ A) (by
    intro x _ h
    by_contra hx
    simp [hx] at h)]
  simp only [filter_mem_eq_inter,univ_inter]
  apply sum_congr rfl
  intro x hx
  rw [sum_comm (s := A)]
  have e := Fintype.sum_equiv (Equiv.addLeft x) (fun d => if x+d ∈ A ∧ x+(d+d) ∈ A then (1 : ℂ) else 0)
    (fun y => if y ∈ A ∧ y+y-x ∈ A then (1 : ℂ) else 0) (by
      intro d
      simp only [show Equiv.addLeft x d = x+d from rfl,show x+d+(x+d)-x = x+(d+d) by abel])
  simp only [hx,true_and]
  rw [e]
  simp [show ∀ z y : G, x+z = y+y ↔ z = y+y-x by
    intro z y; rw [eq_sub_iff_add_eq,add_comm z],ite_and]

def term (A : Finset G) (χ : AddChar G ℂ) := ft A χ ^ 2 * ft A ((χ^2)⁻¹)

lemma formula (A : Finset G) :
    ∑ χ, term A χ = (Fintype.card G : ℂ) * T A := by
  have expand (χ : AddChar G ℂ) : term A χ =
      ∑ x ∈ A, ∑ z ∈ A, ∑ y ∈ A, conj (χ (x+z-(y+y))) := by
    unfold term ft
    rw [sq,sum_mul,sum_mul]
    apply sum_congr rfl
    intro x _
    rw [mul_sum _ _ (conj (χ x)),sum_mul]
    simp only [mul_sum,AddChar.inv_apply,mul_apply,sq,
      sub_eq_add_neg,neg_add,AddChar.map_add_eq_mul,map_mul]
  simp_rw [expand]
  rw [count,sum_comm,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro z _
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro y _
  rw [← map_sum, AddChar.sum_apply_eq_ite]
  simp [sub_eq_zero]; split <;> simp

/-- ana.finfourier.three-terms.proof -/
theorem progressions (A : Finset G) (odd : Odd (Fintype.card G)) :
    (T A : ℂ) = (∑ χ, term A χ) / (Fintype.card G : ℂ) ∧
    ∀ M : ℝ, 0 ≤ M → (∀ χ ≠ 1, ‖ft A χ‖ ≤ M) →
      |(T A : ℝ) - (#A : ℝ)^3 / Fintype.card G| ≤ M * #A := by
  constructor
  · rw [formula,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  intro M hm bound
  let R := (univ : Finset (AddChar G ℂ)).erase 1
  have p : ∑ χ, ‖ft A χ‖^2 = (Fintype.card G : ℝ) * #A := by
    simpa [ft] using parseval A id
  have cop : (Nat.card (AddChar G ℂ)).Coprime 2 := by
    rw [Nat.coprime_two_right,Nat.card_eq_fintype_card,AddChar.card_eq]; exact odd
  have q : ∑ χ : AddChar G ℂ, ‖ft A ((χ^2)⁻¹)‖^2 = (Fintype.card G : ℝ) * #A :=
    (Fintype.sum_equiv ((powCoprime cop).trans (Equiv.inv _)) _ (fun χ => ‖ft A χ‖^2)
      (fun _ => rfl)).trans p
  have cs := Real.sum_mul_le_sqrt_mul_sqrt univ (fun χ => ‖ft A χ‖)
    (fun χ => ‖ft A ((χ^2)⁻¹)‖)
  rw [p,q,Real.mul_self_sqrt (by positivity)] at cs
  have est : ‖∑ χ ∈ R, term A χ‖ ≤ M * ((Fintype.card G : ℝ) * #A) := by
    refine (norm_sum_le _ _).trans ?_
    apply le_trans _ (mul_le_mul_of_nonneg_left cs hm)
    rw [mul_sum]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ R) (by intros; positivity))
    apply sum_le_sum
    intro χ hχ
    simp only [term,norm_mul,norm_pow,sq ‖_‖,mul_assoc]
    exact mul_le_mul_of_nonneg_right (bound χ (mem_erase.mp hχ).1) (by positivity)
  have main : term A 1 = (#A : ℂ)^3 := by simp [term,trivialTerm]; ring
  unfold R at est
  rw [sum_erase_eq_sub (mem_univ _),formula,main] at est
  have real : |(Fintype.card G : ℝ) * T A - (#A : ℝ)^3| ≤ M * (Fintype.card G * #A) := by
    rw [← Real.norm_eq_abs,← Complex.norm_real]
    push_cast
    exact est
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < Fintype.card G by positivity)
  rw [← abs_of_pos (show (0 : ℝ) < Fintype.card G by positivity),← abs_mul,
    mul_sub,abs_of_pos (show (0 : ℝ) < Fintype.card G by positivity),mul_div_cancel₀ _ (by positivity)]
  linarith


/-- ana.finfourier.three-terms.proof, obstruction to dropping nonnegativity. -/
theorem negativeBound :
    ∃ (A : Finset (ZMod 1)) (M : ℝ), Odd (Fintype.card (ZMod 1)) ∧
      (∀ χ ≠ 1, ‖ft A χ‖ ≤ M) ∧
      M * #A < |(T A : ℝ) - (#A : ℝ)^3 / Fintype.card (ZMod 1)| := by
  refine ⟨univ,-1,by simp,?_,?_⟩
  · intro χ h
    apply (h _).elim
    ext x
    rw [Subsingleton.elim x 0]
    simp
  exact lt_of_lt_of_le (by simp : (-1 : ℝ) * #(univ : Finset (ZMod 1)) < 0)
    (abs_nonneg _)

