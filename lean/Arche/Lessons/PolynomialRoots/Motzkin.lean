import Mathlib

namespace Arche.Lessons.PolynomialRoots.Motzkin
open Finset
noncomputable section

/-- ring.roots.false-sum-squares.witness, AM-GM with three equal weights. -/
theorem nonnegative (x y : ℝ) :
    0 ≤ x^4*y^2 + x^2*y^4 + 1 - 3*x^2*y^2 := by
  have h := Real.geom_mean_le_arith_mean3_weighted
    (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num : (0:ℝ) ≤ 1/3)
    (by norm_num : (0:ℝ) ≤ 1/3) (by positivity : 0 ≤ x^4*y^2)
    (by positivity : 0 ≤ x^2*y^4) (by norm_num : (0:ℝ) ≤ 1) (by norm_num)
  rw [← Real.mul_rpow (by positivity) (by positivity),
    show x^4*y^2*(x^2*y^4) = (x^2*y^2)^3 by ring,
    ← Real.rpow_natCast_mul (by positivity), Real.one_rpow] at h
  norm_num at h
  linarith

-- A polynomial is represented by its finitely supported array of coefficients.
abbrev Poly := (ℕ × ℕ) →₀ ℝ

def square (h : Poly) (a b : ℕ) :=
  ∑ r ∈ range (a+1), ∑ s ∈ range (b+1), h (r,s) * h (a-r,b-s)

def mot (a b : ℕ) : ℝ :=
  if (a,b) = (4,2) ∨ (a,b) = (2,4) ∨ (a,b) = (0,0) then 1
  else if (a,b) = (2,2) then -3 else 0

private lemma middle (h : Poly) (a b : ℕ)
    (bound : ∀ r s, r ≤ 2*a → s ≤ 2*b → h (r,s) ≠ 0 →
      h (2*a-r,2*b-s) ≠ 0 → r = a ∧ s = b) :
    square h (2*a) (2*b) = h (a,b)^2 := by
  unfold square
  rw [sum_eq_single_of_mem a (mem_range.mpr (by omega))]
  · rw [sum_eq_single_of_mem b (mem_range.mpr (by omega))]
    · rw [show 2*a-a = a by omega, show 2*b-b = b by omega, sq]
    · intro s hs ne
      have := mem_range.mp hs
      by_contra hn
      exact ne (bound a s (by omega) (by omega) (left_ne_zero_of_mul hn)
        (right_ne_zero_of_mul hn)).2
  · intro r hr ne
    apply sum_eq_zero
    intro s hs
    have := mem_range.mp hr
    have := mem_range.mp hs
    by_contra hn
    exact ne (bound r s (by omega) (by omega) (left_ne_zero_of_mul hn)
      (right_ne_zero_of_mul hn)).1

variable {n : ℕ} (h : Fin n → Poly)
    (eq : ∀ a b, (∑ i, square (h i) a b) = mot a b)

include eq in
private lemma eliminate (a b : ℕ) (zero : mot (2*a) (2*b) = 0)
    (bound : ∀ i r s, r ≤ 2*a → s ≤ 2*b → h i (r,s) ≠ 0 →
      h i (2*a-r,2*b-s) ≠ 0 → r = a ∧ s = b) :
    ∀ i, h i (a,b) = 0 := by
  have e := (eq (2*a) (2*b)).trans zero
  simp_rw [fun i => middle (h i) a b (bound i)] at e
  exact fun i => sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (h j (a,b)))).mp e i (mem_univ i))

include eq in
private lemma degreeBound (i : Fin n) (r s : ℕ) (nz : h i (r,s) ≠ 0) : r+s ≤ 3 := by
  classical
  let S := univ.biUnion fun j => (h j).support
  have mem (j : Fin n) (x y : ℕ) (e : h j (x,y) ≠ 0) : (x,y) ∈ S :=
    mem_biUnion.mpr ⟨j, mem_univ j, Finsupp.mem_support_iff.mpr e⟩
  let d := fun p : ℕ × ℕ => p.1 + p.2
  obtain ⟨p,hp,maxD⟩ := S.exists_max_image d ⟨_,mem i r s nz⟩
  by_contra! big
  have dp : 3 < d p := lt_of_lt_of_le big (maxD _ (mem i r s nz))
  obtain ⟨⟨a,b⟩,hab,maxA⟩ := (S.filter fun t => d t = d p).exists_max_image
    Prod.fst ⟨p,mem_filter.mpr ⟨hp,rfl⟩⟩
  obtain ⟨m,e⟩ := mem_filter.mp hab
  have bd (j : Fin n) (x y : ℕ) (v : h j (x,y) ≠ 0) :
      x+y ≤ a+b ∧ (x+y = a+b → x ≤ a) := by
    refine ⟨(maxD _ (mem j x y v)).trans_eq e.symm, fun t => ?_⟩
    exact maxA _ (mem_filter.mpr ⟨mem j x y v, t.trans e⟩)
  have large : 3 < a+b := dp.trans_eq e.symm
  have z : mot (2*a) (2*b) = 0 := by
    simp only [mot, Prod.mk.injEq]; split_ifs <;> first | rfl | omega
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp m
  apply Finsupp.mem_support_iff.mp hj
  apply eliminate h eq a b z _ j
  intro k x y hx hy v w
  have u := bd k x y v
  have t := bd k _ _ w
  omega

include eq in
private lemma axes (i : Fin n) (x y : ℕ) (v : h i (x,y) ≠ 0) :
    x+y ≤ 3 ∧ (x = 0 ↔ y = 0) := by
  have d := degreeBound h eq
  have step (a b : ℕ) (ab : a = 0 ∨ b = 0) (pos : 0 < a+b)
      (prev : ∀ j r s, h j (r,s) ≠ 0 → r = 0 ∨ s = 0 → r+s ≤ a+b) :
      ∀ j, h j (a,b) = 0 := by
    apply eliminate h eq a b
    · simp only [mot, Prod.mk.injEq]; split_ifs <;> first | rfl | omega
    intro j r s hr hs u w
    have := prev j r s u (by omega)
    have := prev j _ _ w (by omega)
    omega
  have axis (k : ℕ) (hk : k ≤ 3) : ∀ j r s, h j (r,s) ≠ 0 →
      r = 0 ∨ s = 0 → r+s ≤ 3-k := by
    induction k with
    | zero => exact fun j r s u _ => d j r s u
    | succ k ih =>
      intro j r s u a
      have old := ih (by omega)
      have := old j r s u a
      by_contra! bad
      exact u (step r s a (by omega) (fun l p q w t => (old l p q w t).trans
        (by omega)) j)
  have := axis 3 le_rfl i x y v
  exact ⟨d i x y v, by omega⟩

include eq in
/-- ring.roots.false-sum-squares.witness, coefficientwise impossibility of a finite SOS. -/
theorem impossible : False := by
  have e := eq 2 2
  have term (i : Fin n) : square (h i) 2 2 = h i (1,1)^2 := by
    apply middle (h i) 1 1
    intro r s hr hs v w
    have := axes h eq i r s v
    have := axes h eq i _ _ w
    omega
  simp_rw [term] at e
  have nn := sum_nonneg (s := univ) (fun i _ => sq_nonneg (h i (1,1)))
  rw [e] at nn
  norm_num [mot] at nn


open Polynomial

private def array (p : ℝ[X][X]) : Poly :=
  Finsupp.onFinset (range (p.natDegree+1) ×ˢ
    range ((p.support.sup fun j => (p.coeff j).natDegree)+1))
    (fun z => (p.coeff z.1).coeff z.2) (by
      rintro ⟨a,b⟩ h
      have nz : p.coeff a ≠ 0 := by intro e; simp [e] at h
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (le_natDegree_of_ne_zero nz)),
        mem_range.mpr (Nat.lt_succ_of_le ((le_natDegree_of_ne_zero h).trans
          (le_sup (f := fun j => (p.coeff j).natDegree) (mem_support_iff.mpr nz))))⟩)

private lemma convolution (p : ℝ[X][X]) (a b : ℕ) :
    ((p^2).coeff a).coeff b = square (array p) a b := by
  rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun r t => p.coeff r * p.coeff t), finsetSum_coeff]
  apply sum_congr rfl
  intro r _
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun s t => (p.coeff r).coeff s * (p.coeff (a-r)).coeff t)]
  rfl

def witness : ℝ[X][X] :=
  C (X^2) * X^4 + C (X^4) * X^2 + 1 - C (3*X^2) * X^2

private lemma witnessCoeff (a b : ℕ) : (witness.coeff a).coeff b = mot a b := by
  simp only [witness, coeff_sub, coeff_add, coeff_C_mul_X_pow, coeff_one, mot,
    Prod.mk.injEq]
  by_cases a4 : a = 4
  · subst a; simp [coeff_X_pow]
  by_cases a2 : a = 2
  · subst a
    simp [coeff_X_pow, show (3:ℝ[X])*X^2 = C (3:ℝ)*X^2 by rw [map_ofNat]]
    split_ifs <;> first | omega | norm_num
  by_cases a0 : a = 0 <;> simp [a4,a2,a0,coeff_one]

/-- ring.roots.false-sum-squares.witness, the same obstruction in ℝ[y][x]. -/
theorem motzkin : (∀ x y : ℝ, 0 ≤ witness.evalEval y x) ∧
    ∀ k : ℕ, ¬∃ p : Fin k → ℝ[X][X], witness = ∑ i, p i ^ 2 := by
  constructor
  · intro x y
    simp only [witness,evalEval,eval_pow,eval_mul,eval_add,eval_sub,eval_C,eval_X,eval_one,eval_ofNat]
    convert nonnegative x y using 1; ring
  rintro k ⟨p,hp⟩
  apply impossible (fun i => array (p i))
  intro a b
  rw [← witnessCoeff, hp, finsetSum_coeff, finsetSum_coeff]
  exact sum_congr rfl fun i _ => (convolution (p i) a b).symm
end
end Arche.Lessons.PolynomialRoots.Motzkin
