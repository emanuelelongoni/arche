import Mathlib
open Finset
namespace Arche.Lessons.Incidence.SumProduct
open scoped Classical Pointwise
variable {F : Type*} [Field F]
-- Vertical lines and graphs of affine functions.
abbrev Line (F : Type*) := F ⊕ (F × F)
def onLine (p : F × F) : Line F → Prop
  | .inl a => p.1 = a
  | .inr m => p.2 = m.1 * p.1 + m.2

lemma cube (x : ℝ) (hx : 0 ≤ x) : (x ^ ((2:ℝ)/3))^3 = x^2 := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num


lemma estimate (C n N L : ℝ) (hc : 1 ≤ C) (hn : 2 ≤ n) (hN : 1 ≤ N)
    (hl : n^2 ≤ 2*L)
    (h : n*L ≤ C*(N^((2:ℝ)/3)*L^((2:ℝ)/3)+N+L)) :
    n^5 ≤ (6*C)^5 * N^2 := by
  have pn : 0 < n := by linarith
  have pl : 0 < L := by nlinarith
  have pc : 0 < C := by linarith
  have pN : 0 < N := by linarith
  have big : 1 ≤ 6*C := by linarith
  by_cases a : n*L ≤ 3*C*(N^((2:ℝ)/3)*L^((2:ℝ)/3))
  · have b := pow_le_pow_left₀ (by positivity) a 3
    rw [mul_pow, mul_pow, mul_pow, mul_pow, cube _ pN.le, cube _ pl.le] at b
    have d : n^3 * L ≤ (3*C)^3 * N^2 := by
      apply le_of_mul_le_mul_right _ (show 0 < L^2 by positivity)
      linarith
    calc
      n^5 = n^3 * n^2 := by ring
      _ ≤ n^3 * (2*L) := by gcongr
      _ ≤ (6*C)^3 * N^2 := by nlinarith [show 0 ≤ C^3*N^2 by positivity]
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ big (by decide)) (sq_nonneg _)
  by_cases b : n*L ≤ 3*C*N
  · have d : n^3 ≤ 6*C*N := by nlinarith [mul_le_mul_of_nonneg_left hl pn.le]
    calc
      n^5 ≤ n^6 := pow_le_pow_right₀ (by linarith) (by decide)
      _ = (n^3)^2 := by ring
      _ ≤ (6*C*N)^2 := by gcongr
      _ = (6*C)^2*N^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ big (by decide)) (sq_nonneg _)
  have d : n ≤ 3*C := le_of_mul_le_mul_right (by linarith) pl
  calc
    n^5 ≤ (6*C)^5 := by gcongr; linarith
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (by nlinarith)

def incidenceBound (C : ℝ) :=
  ∀ (P : Finset (ℝ × ℝ)) (L : Finset (Line ℝ)),
    (∑ l ∈ L, (#(P.filter fun p => onLine p l) : ℝ)) ≤
      C*((P.card : ℝ)^((2:ℝ)/3)*(L.card : ℝ)^((2:ℝ)/3)+P.card+L.card)

/-- comb.incidence.sum-product.proof. Elekes's grid under the stated incidence bound. -/
theorem sumProduct (C : ℝ) (hc : 1 ≤ C) (st : incidenceBound C) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℝ, 2 ≤ A.card →
      c * (A.card : ℝ)^((5:ℝ)/4) ≤ max ((A+A).card : ℝ) ((A*A).card : ℝ) := by
  have pc : 0 < C := by linarith
  let k := (6*C)^((5:ℝ)/4)
  have pk : 0 < k := by unfold k; positivity
  refine ⟨k⁻¹, by positivity, ?_⟩
  intro A ha
  let P := (A+A) ×ˢ (A*A)
  let B := (A.erase 0) ×ˢ A
  let line : ℝ × ℝ → Line ℝ := fun z => .inr (z.1,-z.1*z.2)
  let L := B.image line
  have cl : L.card = (A.erase 0).card * A.card := by
    rw [← card_product, show L = B.image line from rfl, card_image_iff.mpr]
    intro x hx y _ e
    have nz := (mem_erase.mp (mem_product.mp hx).1).1
    simp only [line, Sum.inr.injEq, Prod.mk.injEq] at e
    exact Prod.ext e.1 (mul_left_cancel₀ (neg_ne_zero.mpr nz) (by rw [← e.1] at e; exact e.2))
  have hl : (A.card : ℝ)^2 ≤ 2*L.card := by
    rw [cl]
    have lo : A.card ≤ (A.erase 0).card + 1 := by
      by_cases h : (0:ℝ) ∈ A
      · rw [card_erase_add_one h]
      · simp [erase_eq_of_notMem h]
    exact_mod_cast (show A.card^2 ≤ 2*((A.erase 0).card*A.card) by nlinarith)
  have lower : (A.card : ℝ)*L.card ≤ ∑ l ∈ L, (#(P.filter fun p => onLine p l) : ℝ) := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro l hl'
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hl'
    obtain ⟨ha',hb⟩ := mem_product.mp hab
    apply Nat.cast_le.mpr
    refine card_le_card_of_injOn (fun c => (b+c,a*c)) ?_ ?_
    · intro c h
      refine mem_filter.mpr ⟨mem_product.mpr ⟨add_mem_add hb h,
        mul_mem_mul (mem_of_mem_erase ha') h⟩, ?_⟩
      simp only [line,onLine]
      ring
    · intro x _ y _ h
      exact add_left_cancel (congrArg Prod.fst h)
  obtain ⟨a,h⟩ := card_pos.mp (show 0 < A.card by omega)
  have hp : 1 ≤ (P.card : ℝ) := by
    exact_mod_cast (show 1 ≤ P.card from card_pos.mpr
      ⟨(a+a,a*a),mem_product.mpr ⟨add_mem_add h h,mul_mem_mul h h⟩⟩)
  have bound := estimate C A.card P.card L.card hc (by exact_mod_cast ha) hp hl
    (lower.trans (st P L))
  rw [inv_mul_le_iff₀ pk]
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
  unfold k
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity), ← Real.rpow_mul_natCast (by positivity)]
  norm_num
  apply bound.trans
  rw [show P.card = _ from card_product _ _, Nat.cast_mul]
  have mm : ((A+A).card : ℝ) * (A*A).card ≤
      max ((A+A).card : ℝ) ((A*A).card : ℝ) ^ 2 := by
    rw [sq]; gcongr <;> simp
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity) mm 2).trans_eq
    (pow_mul _ 2 2).symm) (by positivity)
end Arche.Lessons.Incidence.SumProduct
