import Mathlib

namespace Arche.Lessons.Astra.ProbLine2.More
open MeasureTheory
noncomputable section

abbrev I (n : ℕ) := Fin 3 × Fin n
abbrev Ω (n : ℕ) := I n × Bool

variable {n : ℕ}

def x (i : I n) : ℝ := ![-1,0,1] i.1

def line (a b : ℝ) (i : I n) := a + b * x i

def P (k : ℝ) (y : I n → ℝ) : I n → ℝ :=
  line ((∑ i, y i) / (3*n)) (k * (∑ i, x i * y i) / (2*n))

def model (n : ℕ) (k : ℝ) : Submodule ℝ (I n → ℝ) where
  carrier := {y | ∃ a b, k*b = b ∧ y = line a b}
  zero_mem' := ⟨0, 0, by simp, by ext; simp [line]⟩
  add_mem' := by
    rintro y z ⟨a,b,hb,rfl⟩ ⟨c,d,hd,rfl⟩
    exact ⟨a+c,b+d,by rw [mul_add,hb,hd],by ext; simp [line]; ring⟩
  smul_mem' := by
    rintro r y ⟨a,b,hb,rfl⟩
    exact ⟨r*a,r*b,by rw [mul_left_comm,hb],by ext; simp [line]; ring⟩

lemma centered : ∑ i : I n, x i = 0 := by
  simp [Fintype.sum_prod_type, x, Fin.sum_univ_three]

lemma length : ∑ i : I n, x i ^ 2 = 2 * n := by
  simp [Fintype.sum_prod_type, x, Fin.sum_univ_three]
  ring

lemma square (a b : ℝ) :
    ∑ i : I n, (line a b i)^2 = (3*n:ℝ)*a^2 + (2*n:ℝ)*b^2 := by
  simp only [line, add_sq, mul_pow, Finset.sum_add_distrib, ← Finset.mul_sum,
    centered, length, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  simp [I]
  ring

lemma sums (a b : ℝ) :
    (∑ i : I n, line a b i) = (3*n:ℝ)*a ∧
    (∑ i : I n, x i * line a b i) = b * (2*n) := by
  simp only [line, mul_add, mul_left_comm (x _) b, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, centered, ← sq, length,
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  simp [I]

def Projects (n : ℕ) (k : ℝ) : Prop :=
  ∀ y : I n → ℝ, P k y ∈ model n k ∧
    ∀ z ∈ model n k, (∑ i, (y i - P k y i) * z i) = 0

lemma projects (hn : 0 < n) {k : ℝ} (hk : k = 0 ∨ k = 1) : Projects n k := by
  have hn' : 0 < (n : ℝ) := by positivity
  intro y
  let a := (∑ i, y i) / (3*n)
  let b := k * (∑ i, x i * y i) / (2*n)
  refine ⟨⟨a,b,by rcases hk with h|h <;> simp [h,b],rfl⟩, ?_⟩
  rintro z ⟨u,v,hv,rfl⟩
  have hs : ∑ i, (y i - P k y i) = 0 := by
    rw [Finset.sum_sub_distrib, P, (sums _ _).1]
    field_simp
    ring
  have ht : ∑ i, x i * (y i - P k y i) = (1-k) * ∑ i, x i * y i := by
    simp only [mul_sub, Finset.sum_sub_distrib, P, (sums _ _).2]
    field_simp
  simp only [show ∀ i : I n, line u v i = u + v*x i from fun _ => rfl, mul_add,
    mul_left_comm (_ - _) v, mul_comm (_ - _) (x _), Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, hs, ht]
  linear_combination -(∑ i, x i * y i) * hv

open scoped ENNReal

def law (n : ℕ) : Measure (Ω n) :=
  ((3*n*2:ℝ≥0∞)⁻¹) • Measure.count

lemma probability (hn : 0 < n) : IsProbabilityMeasure (law n) := by
  constructor
  simp [law, Measure.count_univ, ENat.card_eq_coe_fintype_card, Ω, I]

  apply ENNReal.inv_mul_cancel <;> simp [hn.ne']
  finiteness

lemma expect (f : Ω n → ℝ) :
    (∫ w, f w ∂law n) = (3*n*2:ℝ)⁻¹ * ∑ i, (f (i,true) + f (i,false)) := by
  rw [law, integral_smul_measure, integral_count, Fintype.sum_prod_type]
  simp

/-- Choose one coordinate uniformly and then one of the two signs uniformly. -/
def R (n : ℕ) (σ : ℝ) := Real.sqrt (3*n) * σ

def err (σ : ℝ) (i : I n) (w : Ω n) : ℝ :=
  if w.1 = i then if w.2 then R n σ else -R n σ else 0

lemma rsq (σ : ℝ) : R n σ ^ 2 = 3*n*σ^2 := by
  rw [R, mul_pow, Real.sq_sqrt (by positivity)]

def EqualErrors (n : ℕ) (σ : ℝ) : Prop :=
  (∀ i : I n, (∫ w, err σ i w ∂law n) = 0) ∧
  (∀ i j : I n, (∫ w, err σ i w * err σ j w ∂law n) = if i = j then σ^2 else 0)

lemma errors (hn : 0 < n) (σ : ℝ) : EqualErrors n σ := by
  constructor
  · intro i
    rw [expect]
    simp [err, Finset.sum_add_distrib]
  · intro i j
    rw [expect, Finset.sum_eq_single i]
    · by_cases h : i = j
      · simp [err, h, ← sq, rsq]
        field_simp
        ring
      · simp [err, h]
    · intro k _ h
      simp [err, h]
    · simp

def loss (d σ k : ℝ) (w : Ω n) :=
  ∑ i, (P k (fun j => line 0 d j + err σ j w) i - line 0 d i)^2

def risk (n : ℕ) (d σ k : ℝ) := ∫ w : Ω n, loss d σ k w ∂law n

lemma loss_at (d σ k : ℝ) (j : I n) (s : Bool) :
    let r := if s then R n σ else -R n σ
    loss d σ k (j,s) = (3*n:ℝ)*(r/(3*n))^2 +
      (2*n:ℝ)*(k*(d*(2*n) + x j * r)/(2*n) - d)^2 := by
  intro r
  have he : (∑ i, err σ i (j,s)) = r := by simp [err, r]
  have hx : (∑ i, x i * err σ i (j,s)) = x j * r := by simp [err, r, mul_ite]
  unfold loss P
  simp only [mul_add, Finset.sum_add_distrib, (sums _ _).1, (sums _ _).2, he, hx,
    mul_zero, zero_add]
  rw [← square (n := n)]
  exact Finset.sum_congr rfl fun i _ => by unfold line; ring

lemma expected (hn : 0 < n) (d σ k : ℝ) :
    risk n d σ k = 2*n*((k-1)*d)^2 + (1+k^2)*σ^2 := by
  have hn' : 0 < (n : ℝ) := by positivity
  have pair (j : I n) :
      loss d σ k (j,true) + loss d σ k (j,false) =
        (2*σ^2 + 4*n*((k-1)*d)^2) + (3*k^2*σ^2)*x j^2 := by
    rw [loss_at, loss_at]
    simp only [Bool.false_eq_true, ite_true, ite_false]
    field_simp
    ring_nf
    simp only [rsq]
    ring
  rw [risk, expect]
  simp_rw [pair]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, length, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  simp only [I, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
  field_simp
  ring

lemma comparison (hn : 0 < n) (d σ : ℝ) :
    risk n d σ 1 = 2*σ^2 ∧ risk n d σ 0 = σ^2 + 2*n*d^2 ∧
    (risk n d σ 1 < risk n d σ 0 ↔ σ^2 < 2*n*d^2) := by
  rw [expected hn, expected hn]
  refine ⟨by ring, by ring, ?_⟩
  constructor <;> intro h <;> linarith

lemma truth (d : ℝ) (hd : d ≠ 0) :
    model 1 0 < model 1 1 ∧ line 0 d ∈ model 1 1 ∧ line 0 d ∉ model 1 0 ∧
      P 0 (line 0 d : I 1 → ℝ) = 0 := by
  have yes : line 0 d ∈ model 1 1 := ⟨0,d,one_mul _,rfl⟩
  have no : line 0 d ∉ model 1 0 := by
    rintro ⟨a,b,hb,h⟩
    have l := congrFun h (0,0)
    have r := congrFun h (2,0)
    norm_num [line,x] at l r hb
    exact hd (by linarith)
  refine ⟨⟨?_,fun h => no (h yes)⟩,yes,no,?_⟩
  · rintro y ⟨a,b,_,h⟩
    exact ⟨a,b,one_mul _,h⟩
  · ext i
    rw [P, (sums _ _).1]
    simp [line]

/-- At each repetition count use the uniform signed-coordinate experiment.
The two models are the horizontal lines and all lines at -1, 0, 1. -/
theorem certificate (σ : ℝ) (hσ : 0 < σ) :
    let d := σ / 2
    IsProbabilityMeasure (law 1) ∧ EqualErrors 1 σ ∧
    model 1 0 < model 1 1 ∧ line 0 d ∈ model 1 1 ∧ line 0 d ∉ model 1 0 ∧
    P 0 (line 0 d : I 1 → ℝ) = 0 ∧ Projects 1 0 ∧ Projects 1 1 ∧
    risk 1 d σ 1 = 2 * σ^2 ∧ risk 1 d σ 0 = 3/2 * σ^2 ∧
    risk 1 d σ 0 < risk 1 d σ 1 ∧
    (∀ n : ℕ, 0 < n → IsProbabilityMeasure (law n) ∧ EqualErrors n σ ∧
      Projects n 0 ∧ Projects n 1 ∧
      ∀ b : ℝ, risk n b σ 1 < risk n b σ 0 ↔ σ^2 < 2*n*b^2) ∧
    (∀ b : ℝ, b ≠ 0 → ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, risk n b σ 1 < risk n b σ 0) := by
  intro d
  obtain ⟨sub,yes,no,hp⟩ := truth d (by unfold d; positivity)
  obtain ⟨h1,h0,_⟩ := comparison (n := 1) (by decide) d σ
  have h : risk 1 d σ 0 = 3/2 * σ^2 := by rw [h0]; unfold d; push_cast; ring
  refine ⟨probability (by decide), errors (by decide) σ, sub, yes, no, hp,
    projects (by decide) (.inl rfl), projects (by decide) (.inr rfl), h1, h,
    by rw [h,h1]; linarith [sq_pos_of_pos hσ], ?_, ?_⟩
  · intro n hn
    exact ⟨probability hn, errors hn σ, projects hn (.inl rfl), projects hn (.inr rfl),
      fun b => (comparison hn b σ).2.2⟩
  · intro b hb
    obtain ⟨m,hm⟩ := exists_nat_gt (σ^2 / (2*b^2))
    refine ⟨m+1, Nat.succ_pos _, ?_⟩
    intro n hn
    rw [(comparison (Nat.zero_lt_of_lt hn) b σ).2.2]
    have h' := (div_lt_iff₀ (by positivity : 0 < 2*b^2)).mp
      (hm.trans (show (m : ℝ) < n by exact_mod_cast hn))
    linarith

end
end Arche.Lessons.Astra.ProbLine2.More
