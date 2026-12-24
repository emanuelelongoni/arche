import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Localization.Integer
import Mathlib.Tactic
import Arche.Lessons.Hypergeometric.Defs

namespace Arche.Lessons.Hypergeometric.Zeilberger
open Finset Polynomial Filter Defs
noncomputable section

variable {K : Type*} [Field K]

/-- The data of the family. `P` is a polynomial in `k` whose coefficients are polynomials in `n`. -/
structure Data (K : Type*) [Field K] (ι κ : Type*) where
  P : K[X][X]
  P0 : P ≠ 0
  x : K
  x0 : x ≠ 0
  (a b c : ι → ℕ)
  ha : ∀ i, 1 ≤ a i
  (u v w : κ → ℤ)
  /-- one factor of the denominator is `k!` -/
  j₀ : κ
  hj₀ : u j₀ = 0 ∧ v j₀ = 1 ∧ w j₀ = 0
  /-- at least one other factor has `v < 0` -/
  j₁ : κ
  hj₁ : v j₁ < 0

/-- The value of a polynomial in two variables at `(n, k)`. -/
def ev (n k : K) : K[X][X] →+* K := (evalRingHom n).comp (evalRingHom (C k))

/-- `m!` for integers `m ≥ 0`. -/
def fact (K : Type*) [Field K] (m : ℤ) : K := (m.toNat.factorial : K)

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (d : Data K ι κ)

/-- The term `F(n,k)`; it is 0 for `k < 0`, and `1/m! = 0` for `m < 0`. -/
def Data.F (n : ℕ) (k : ℤ) : K := if k < 0 then 0 else
  ev (n : K) (k : K) d.P * d.x ^ k * (∏ i, fact K (d.a i * n + d.b i * k + d.c i)) *
    ∏ j, invFact K (d.u j * n + d.v j * k + d.w j)

/-- The bound for the order. -/
def Data.I : ℕ := ∑ i, d.b i + ∑ j, (d.v j).natAbs

def Data.μ : ℕ := ∑ i, d.a i + ∑ j, (d.u j).natAbs

/-- The sum over all integers `k`. -/
def Data.S (n : ℕ) : K := ∑ᶠ k : ℤ, d.F n k

lemma F_neg (n : ℕ) {k : ℤ} (h : k < 0) : d.F n k = 0 := by simp [Data.F, h]

/-- `F(n,k) = 0` for large `k`, because one factor of the denominator has `v < 0`. -/
lemma F_large (n : ℕ) : ∃ B : ℤ, ∀ k, B ≤ k → d.F n k = 0 := by
  refine ⟨|d.u d.j₁ * n + d.w d.j₁| + 1, fun k hk => ?_⟩
  have h1 := le_abs_self (d.u d.j₁ * n + d.w d.j₁)
  have h2 := abs_nonneg (d.u d.j₁ * n + d.w d.j₁)
  have neg : d.u d.j₁ * n + d.v d.j₁ * k + d.w d.j₁ < 0 := by nlinarith [d.hj₁]
  rw [Data.F, ite_eq_right (by omega), prod_eq_zero (mem_univ d.j₁) (invFact_neg neg), mul_zero]

lemma F_finite (n : ℕ) : (Function.support (d.F n)).Finite := by
  obtain ⟨B, hB⟩ := F_large d n
  refine (Set.finite_Ico 0 B).subset fun k hk => ?_
  constructor <;> by_contra h
  · exact hk (F_neg d n (by omega))
  · exact hk (hB k (by omega))

/-! ### Step 1: a common factor -/

/-- The product of the `l` linear factors `α n + β k + γ + s`, `1 ≤ s ≤ l`. -/
def lin (α β γ : ℤ) (l : ℕ) : K[X][X] :=
  ∏ s ∈ range l, (C (C (α : K) * X + C ((γ : K) + s + 1)) + C (C (β : K)) * X)

lemma lin_degree (α β γ : ℤ) (l : ℕ) : (lin (K := K) α β γ l).natDegree ≤ l := by
  refine (natDegree_prod_le _ _).trans ((sum_le_card_nsmul _ _ 1 fun s _ => ?_).trans (by simp))
  exact (natDegree_add_le _ _).trans (by
    rw [natDegree_C]; simpa using (natDegree_C_mul_le (C (β : K)) X).trans natDegree_X_le)

lemma lin_ev (α β γ : ℤ) (l : ℕ) (n : ℕ) (k : ℤ) : ev (n : K) (k : K) (lin α β γ l) =
    ∏ s ∈ range l, (((α * n + β * k + γ : ℤ) : K) + s + 1) := by
  rw [lin, map_prod]
  refine prod_congr rfl fun s _ => ?_
  simp [ev]; ring

lemma fact_shift {m : ℤ} (hm : 0 ≤ m) (l : ℕ) :
    fact K (m + l) = (∏ s ∈ range l, ((m : K) + s + 1)) * fact K m := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hm
  induction l with
  | zero => simp
  | succ l ih =>
    rw [prod_range_succ, mul_right_comm, ← ih, fact, fact]
    rw [show ((m : ℤ) + (l + 1 : ℕ)).toNat = m + l + 1 by omega,
      show ((m : ℤ) + l).toNat = m + l by omega, Nat.factorial_succ]
    push_cast; ring

section
variable [CharZero K]

/-- `1/m! = (m+1)(m+2)⋯(m+l)/(m+l)!` for all integers `m` and `l ≥ 0`. -/
lemma invFact_shift (m : ℤ) (l : ℕ) :
    invFact K m = (∏ s ∈ range l, ((m : K) + s + 1)) * invFact K (m + l) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [ih, prod_range_succ, invFact_step (m + l)]
    push_cast; rw [← add_assoc]; ring

/-- The maximum of `u i' + v j'` for `0 ≤ i' ≤ I`, `0 ≤ j' ≤ J`. -/
def Data.M (J : ℕ) (j : κ) : ℤ := d.I * max (d.u j) 0 + J * max (d.v j) 0

omit [CharZero K] in
/-- The number of linear factors in the `j`-th factorial of the denominator. -/
lemma M_bounds (J : ℕ) (j : κ) {i' j' : ℕ} (hi : i' ≤ d.I) (hj : j' ≤ J) :
    0 ≤ d.M J j - d.u j * i' - d.v j * j' ∧
    d.M J j - d.u j * i' - d.v j * j' ≤ |d.u j| * d.I + |d.v j| * J := by
  have key : ∀ (z : ℤ) (m n : ℕ), m ≤ n →
      0 ≤ n * max z 0 - z * m ∧ n * max z 0 - z * m ≤ |z| * n := by
    intro z m n h
    have h' : (m : ℤ) ≤ n := by exact_mod_cast h
    have m0 : (0 : ℤ) ≤ m := by positivity
    rcases le_total 0 z with hz | hz
    · rw [max_eq_left hz, abs_of_nonneg hz]; constructor <;> nlinarith
    · rw [max_eq_right hz, abs_of_nonpos hz]; constructor <;> nlinarith
  have h1 := key (d.u j) i' d.I hi
  have h2 := key (d.v j) j' J hj
  rw [Data.M]; constructor <;> linarith

/-- The polynomial `P(n+i', k+j')`. -/
def shiftP (P : K[X][X]) (i' j' : ℕ) : K[X][X] :=
  taylor (C (j' : K)) (P.map (taylorAlgHom (i' : K)).toRingHom)

omit [CharZero K] in
lemma shiftP_degree (P : K[X][X]) (i' j' : ℕ) : (shiftP P i' j').natDegree ≤ P.natDegree := by
  rw [shiftP, natDegree_taylor]; exact natDegree_map_le

omit [CharZero K] in
lemma shiftP_ev (P : K[X][X]) (i' j' : ℕ) (n k : K) :
    ev n k (shiftP P i' j') = ev (n + i') (k + j') P := by
  set φ := (taylorAlgHom (i' : K)).toRingHom
  have e : (C k + C (j' : K) : K[X]) = φ (C (k + j')) := by
    change _ = taylor (i' : K) (C (k + j'))
    rw [taylor_C, C_add]
  simp only [ev, shiftP, RingHom.comp_apply, coe_evalRingHom, taylor_eval]
  rw [e, eval_map, eval₂_hom]
  exact taylor_eval ..

/-- The polynomial `Q_{i'j'}`. -/
def Data.Q (J i' j' : ℕ) : K[X][X] :=
  shiftP d.P i' j' * C (C (d.x ^ j')) *
    (∏ i, lin (d.a i) (d.b i) (d.c i) (d.a i * i' + d.b i * j')) *
    ∏ j, lin (d.u j) (d.v j) (d.w j + d.u j * i' + d.v j * j')
      (d.M J j - d.u j * i' - d.v j * j').toNat

/-- The common factor `h(n,k)`. -/
def Data.h (J n : ℕ) (k : ℤ) : K :=
  d.x ^ k * (∏ i, fact K (d.a i * n + d.b i * k + d.c i)) *
    ∏ j, invFact K (d.u j * n + d.v j * k + d.w j + d.M J j)

omit [CharZero K] in
/-- Step 1, the degree. -/
theorem Q_degree (J : ℕ) {i' j' : ℕ} (hi : i' ≤ d.I) (hj : j' ≤ J) :
    (d.Q J i' j').natDegree ≤ d.P.natDegree + d.μ * d.I + d.I * J := by
  have h1 : (∏ i, lin (K := K) (d.a i) (d.b i) (d.c i) (d.a i * i' + d.b i * j')).natDegree ≤
      ∑ i, (d.a i * d.I + d.b i * J) :=
    (natDegree_prod_le _ _).trans (sum_le_sum fun i _ =>
      (lin_degree _ _ _ _).trans (by gcongr))
  have h2 : (∏ j, lin (K := K) (d.u j) (d.v j) (d.w j + d.u j * i' + d.v j * j')
      (d.M J j - d.u j * i' - d.v j * j').toNat).natDegree ≤
      ∑ j, ((d.u j).natAbs * d.I + (d.v j).natAbs * J) :=
    (natDegree_prod_le _ _).trans (sum_le_sum fun j _ => (lin_degree _ _ _ _).trans (by
      have := (M_bounds d J j hi hj).2
      rw [Int.toNat_le]; push_cast; exact this))
  have h3 := shiftP_degree d.P i' j'
  have h4 : (shiftP d.P i' j' * C (C (d.x ^ j'))).natDegree ≤ d.P.natDegree :=
    (natDegree_mul_C_le _ _).trans h3
  have total : d.P.natDegree + ∑ i, (d.a i * d.I + d.b i * J) +
      ∑ j, ((d.u j).natAbs * d.I + (d.v j).natAbs * J) =
      d.P.natDegree + d.μ * d.I + d.I * J := by
    have e : d.I * J = (∑ i, d.b i) * J + (∑ j, (d.v j).natAbs) * J := by
      rw [← add_mul]; rfl
    rw [e, Data.μ, sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, ← sum_mul, ← sum_mul]
    ring
  rw [← total]
  exact natDegree_mul_le.trans (add_le_add (natDegree_mul_le.trans (add_le_add h4 h1)) h2)

/-- Step 1, the values: `F(n+i', k+j') = Q_{i'j'}(n,k) h(n,k)` for `k ≥ -J` and large `n`. -/
theorem common_factor (J : ℕ) {i' j' : ℕ} (hi : i' ≤ d.I) (hj : j' ≤ J) {n : ℕ}
    (hn : ∀ i, J * d.b i ≤ n) {k : ℤ} (hk : -(J : ℤ) ≤ k) :
    d.F (n + i') (k + j') = ev (n : K) (k : K) (d.Q J i' j') * d.h J n k := by
  -- the factorials of the denominator
  have den : ∀ j, ev (n : K) (k : K) (lin (d.u j) (d.v j) (d.w j + d.u j * i' + d.v j * j')
      (d.M J j - d.u j * i' - d.v j * j').toNat) * invFact K (d.u j * n + d.v j * k + d.w j + d.M J j)
      = invFact K (d.u j * (n + i' : ℕ) + d.v j * (k + j') + d.w j) := by
    intro j
    have b := (M_bounds d J j hi hj).1
    rw [lin_ev, invFact_shift (d.u j * (n + i' : ℕ) + d.v j * (k + j') + d.w j)
      (d.M J j - d.u j * i' - d.v j * j').toNat, Int.toNat_of_nonneg b]
    congr 1
    · refine prod_congr rfl fun s _ => ?_
      push_cast; ring
    · congr 1; push_cast; ring
  have expand : ev (n : K) (k : K) (d.Q J i' j') * d.h J n k =
      ev (n : K) (k : K) (shiftP d.P i' j') * (d.x ^ j' * d.x ^ k) *
      (∏ i, (ev (n : K) (k : K) (lin (d.a i) (d.b i) (d.c i) (d.a i * i' + d.b i * j')) *
        fact K (d.a i * n + d.b i * k + d.c i))) *
      ∏ j, invFact K (d.u j * (n + i' : ℕ) + d.v j * (k + j') + d.w j) := by
    rw [← prod_congr rfl fun j _ => den j, prod_mul_distrib, prod_mul_distrib, Data.Q, Data.h]
    simp only [map_mul, map_prod]
    have : ev (n : K) (k : K) (C (C (d.x ^ j'))) = d.x ^ j' := by simp [ev]
    rw [this]; ring
  rw [expand]
  rcases lt_or_ge (k + j') 0 with neg | pos
  · -- the factor `k!` gives 0 on both sides
    obtain ⟨h1, h2, h3⟩ := d.hj₀
    rw [F_neg d _ neg, prod_eq_zero (mem_univ d.j₀), mul_zero]
    rw [h1, h2, h3]; exact invFact_neg (by omega)
  · rw [Data.F, ite_eq_right (by omega), shiftP_ev]
    have num : ∀ i, ev (n : K) (k : K) (lin (d.a i) (d.b i) (d.c i) (d.a i * i' + d.b i * j')) *
        fact K (d.a i * n + d.b i * k + d.c i) =
        fact K (d.a i * (n + i' : ℕ) + d.b i * (k + j') + d.c i) := by
      intro i
      have nonneg : 0 ≤ (d.a i : ℤ) * n + d.b i * k + d.c i := by
        have h1 : (J * d.b i : ℤ) ≤ n := by exact_mod_cast hn i
        have h2 : (1 : ℤ) ≤ d.a i := by exact_mod_cast d.ha i
        have h3 : (0 : ℤ) ≤ d.b i := by positivity
        have h4 : (0 : ℤ) ≤ n := by positivity
        have h5 : (0 : ℤ) ≤ d.c i := by positivity
        nlinarith
      rw [lin_ev, show (d.a i : ℤ) * (n + i' : ℕ) + d.b i * (k + j') + d.c i =
        d.a i * n + d.b i * k + d.c i + (d.a i * i' + d.b i * j' : ℕ) by push_cast; ring,
        fact_shift nonneg]
    have pw : d.x ^ j' * d.x ^ k = d.x ^ (k + j') := by
      rw [zpow_add₀ d.x0, zpow_natCast, mul_comm]
    rw [prod_congr rfl fun i _ => num i, pw]
    push_cast; rfl

/-! ### Step 2: a relation between shifts -/

/-- A relation with shifts `k+j`, `0 ≤ j ≤ J`, whose coefficients do not depend on `k`. -/
def Data.Rel (J : ℕ) (α : ℕ → ℕ → K[X]) : Prop :=
  (∃ i ≤ d.I, ∃ j ≤ J, α i j ≠ 0) ∧
  ∀ᶠ n : ℕ in atTop, ∀ k : ℤ, ∑ i ∈ range (d.I + 1), ∑ j ∈ range (J + 1),
    (α i j).eval (n : K) * d.F (n + i) (k + j) = 0

omit [CharZero K] in
/-- More unknowns than linear equations, first over `K(n)`, then without denominators. -/
lemma linear_system {m : Type*} [Fintype m] (N : ℕ) (A : m → Fin N → K[X])
    (h : N < Fintype.card m) :
    ∃ α : m → K[X], α ≠ 0 ∧ ∀ e, ∑ i, α i * A i e = 0 := by
  classical
  let E := RatFunc K
  let L : (m → E) →ₗ[E] (Fin N → E) :=
    { toFun := fun y e => ∑ i, y i * algebraMap K[X] E (A i e)
      map_add' := fun y z => by ext e; simp [add_mul, sum_add_distrib]
      map_smul' := fun s y => by ext e; simp [mul_sum, mul_assoc] }
  have ker : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simpa using h)
  obtain ⟨y, hy, y0⟩ := (Submodule.ne_bot_iff _).mp ker
  obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors K[X]) y
  choose α hα using hs
  have inj : Function.Injective (algebraMap K[X] E) := IsFractionRing.injective _ _
  have s0 : algebraMap K[X] E s ≠ 0 := by
    simp
  have hα' : ∀ i, algebraMap K[X] E (α i) = algebraMap K[X] E s * y i := fun i => by
    rw [hα i, Algebra.smul_def]
  refine ⟨α, fun h => y0 (funext fun i => ?_), fun e => inj ?_⟩
  · have := hα' i
    rw [h] at this
    simpa [s0] using this.symm
  · have := congrFun (LinearMap.mem_ker.mp hy) e
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
    rw [map_sum, map_zero, ← mul_zero (algebraMap K[X] E s), ← this, mul_sum]
    exact sum_congr rfl fun i _ => by rw [map_mul, hα' i, mul_assoc]

omit [CharZero K] in
lemma I_pos : 1 ≤ d.I := by
  have h : (d.v d.j₀).natAbs ≤ ∑ j, (d.v j).natAbs :=
    single_le_sum (f := fun j => (d.v j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ d.j₀)
  rw [d.hj₀.2.1] at h
  simp only [Int.natAbs_one] at h
  rw [Data.I]; omega

theorem relation : ∃ J α, d.Rel J α := by
  set J := d.P.natDegree + d.μ * d.I with hJ
  set N := d.P.natDegree + d.μ * d.I + d.I * J + 1 with hN
  have count : N < Fintype.card (Fin (d.I + 1) × Fin (J + 1)) := by
    have := I_pos d
    simp only [Fintype.card_prod, Fintype.card_fin]
    rw [hN, ← hJ]; nlinarith
  obtain ⟨α, α0, hα⟩ := linear_system N
    (fun (z : Fin (d.I + 1) × Fin (J + 1)) (e : Fin N) => (d.Q J z.1 z.2).coeff e) count
  -- the equation of polynomials in `k`
  have poly : ∑ z, C (α z) * d.Q J z.1 z.2 = 0 := by
    refine AddMonoidAlgebra.ext ?_
    ext1 e
    change (∑ z, C (α z) * d.Q J z.1 z.2).coeff e = (0 : K[X][X]).coeff e
    rw [finsetSum_coeff, coeff_zero]
    simp only [coeff_C_mul]
    rcases lt_or_ge e N with h | h
    · exact hα ⟨e, h⟩
    · refine sum_eq_zero fun z _ => ?_
      rw [coeff_eq_zero_of_natDegree_lt, mul_zero]
      have := Q_degree d J (Nat.lt_succ_iff.mp z.1.2) (Nat.lt_succ_iff.mp z.2.2)
      omega
  let β : ℕ → ℕ → K[X] := fun i j =>
    if h : i < d.I + 1 ∧ j < J + 1 then α (⟨i, h.1⟩, ⟨j, h.2⟩) else 0
  have hβ : ∀ z : Fin (d.I + 1) × Fin (J + 1), β z.1 z.2 = α z := fun z => by
    simp only [β]; rw [dite_eq_left ⟨z.1.2, z.2.2⟩]
  refine ⟨J, β, ?_, ?_⟩
  · obtain ⟨z, hz⟩ := Function.ne_iff.mp α0
    exact ⟨z.1, Nat.lt_succ_iff.mp z.1.2, z.2, Nat.lt_succ_iff.mp z.2.2, by rw [hβ]; exact hz⟩
  · filter_upwards [eventually_ge_atTop (J * max 1 (univ.sup d.b))] with n hn k
    have hb : ∀ i, J * d.b i ≤ n := fun i =>
      (Nat.mul_le_mul_left J ((le_sup (f := d.b) (mem_univ i)).trans (le_max_right _ _))).trans hn
    rcases lt_or_ge k (-(J : ℤ)) with neg | pos
    · refine sum_eq_zero fun i _ => sum_eq_zero fun j hj => ?_
      rw [F_neg d _ (by simp only [mem_range] at hj; omega), mul_zero]
    · have value := congrArg (ev (n : K) (k : K)) poly
      rw [map_sum, map_zero] at value
      rw [Finset.sum_range]
      simp only [Finset.sum_range]
      rw [← Fintype.sum_prod_type']
      calc _ = (∑ z, ev (n : K) (k : K) (C (α z) * d.Q J z.1 z.2)) * d.h J n k := by
            rw [sum_mul]
            refine sum_congr rfl fun z _ => ?_
            rw [hβ z, common_factor d J (Nat.lt_succ_iff.mp z.1.2) (Nat.lt_succ_iff.mp z.2.2) hb pos,
              map_mul, mul_assoc]
            congr 1; simp [ev]
        _ = 0 := by rw [value, zero_mul]

/-! ### Steps 3 and 4: a shortest relation and the function `G` -/

/-- The coefficients of `q(z) = (p(z) - p(1))/(z - 1)` for `p(z) = ∑_{j ≤ J} α_j z^j`. -/
def tail (α : ℕ → K[X]) (J j : ℕ) : K[X] := ∑ l ∈ Ico (j + 1) (J + 1), α l

omit [CharZero K] in
/-- `p(z) = p(1) + (z-1) q(z)`, applied to a sequence whose shift is `z`. -/
lemma divide (α : ℕ → K[X]) (g : ℕ → K) (y : K) (J : ℕ) :
    ∑ j ∈ range (J + 1), (α j).eval y * g j = (∑ j ∈ range (J + 1), α j).eval y * g 0 +
      ∑ j ∈ range J, (tail α J j).eval y * (g (j + 1) - g j) := by
  induction J with
  | zero => simp
  | succ J ih =>
    have t : ∀ j ∈ range (J + 1), (tail α (J + 1) j).eval y * (g (j + 1) - g j) =
        (tail α J j).eval y * (g (j + 1) - g j) + (α (J + 1)).eval y * (g (j + 1) - g j) := by
      intro j hj
      simp only [mem_range] at hj
      rw [tail, sum_Ico_succ_top (by omega), eval_add, add_mul]; rfl
    have last : tail α J J = 0 := by simp [tail]
    rw [sum_range_succ, ih, sum_congr rfl t, sum_add_distrib, ← mul_sum, sum_range_sub,
      sum_range_succ (fun j => (tail α J j).eval y * _) J, last, sum_range_succ α (J + 1), eval_add]
    rw [eval_zero]; ring

/-- `E(n,k) = ∑ γ_{ij}(n) F(n+i,k+j)` with `i ≤ I` and `j < J`. -/
def Data.comb (γ : ℕ → ℕ → K[X]) (J n : ℕ) (k : ℤ) : K :=
  ∑ i ∈ range (d.I + 1), ∑ j ∈ range J, (γ i j).eval (n : K) * d.F (n + i) (k + j)

omit [CharZero K] in
/-- The relation, with `p_i(z) = A_i + (z-1) q_i(z)` inserted. -/
lemma split (α : ℕ → ℕ → K[X]) (J n : ℕ) (k : ℤ) :
    ∑ i ∈ range (d.I + 1), ∑ j ∈ range (J + 1), (α i j).eval (n : K) * d.F (n + i) (k + j) =
    ∑ i ∈ range (d.I + 1), (∑ j ∈ range (J + 1), α i j).eval (n : K) * d.F (n + i) k +
      (d.comb (fun i => tail (α i) J) J n (k + 1) - d.comb (fun i => tail (α i) J) J n k) := by
  rw [Data.comb, Data.comb, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have := divide (α i) (fun j => d.F (n + i) (k + j)) (n : K) J
  simp only [Nat.cast_zero, add_zero] at this
  rw [this, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sub]
  congr 3; push_cast; ring

omit [CharZero K] in
/-- `E(n,k) = 0` for large `k`. -/
lemma comb_large (γ : ℕ → ℕ → K[X]) (J n : ℕ) : ∃ B : ℤ, ∀ k, B ≤ k → d.comb γ J n k = 0 := by
  choose B hB using fun i => F_large d (n + i)
  refine ⟨∑ i ∈ range (d.I + 1), |B i|, fun k hk => sum_eq_zero fun i hi => sum_eq_zero fun j _ => ?_⟩
  rw [hB i, mul_zero]
  have := single_le_sum (f := fun i => |B i|) (fun _ _ => abs_nonneg _) hi
  have := le_abs_self (B i)
  omega

omit [CharZero K] in
/-- Step 3. In a relation with the smallest `J` the polynomials `A_i` are not all 0. -/
theorem shortest {J : ℕ} {α : ℕ → ℕ → K[X]} (h : d.Rel J α)
    (min : ∀ J' < J, ∀ γ, ¬d.Rel J' γ) :
    ∃ i ≤ d.I, ∑ j ∈ range (J + 1), α i j ≠ 0 := by
  by_contra A0
  push Not at A0
  obtain ⟨⟨i, hi, j, hj, ne⟩, rel⟩ := h
  -- the `γ_{ij}` are not all 0
  have γ0 : ∃ i ≤ d.I, ∃ j < J, tail (α i) J j ≠ 0 := by
    by_contra all
    push Not at all
    refine ne ?_
    have last : tail (α i) J J = 0 := by simp [tail]
    have t : ∀ j ≤ J, tail (α i) J j = 0 := fun j hj => by
      rcases hj.lt_or_eq with h | rfl
      · exact all i hi j h
      · exact last
    rcases j with _ | j
    · have h1 := A0 i hi
      rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)] at h1
      have h2 := t 0 (by omega)
      rw [tail] at h2
      rwa [h2, add_zero] at h1
    · have h1 := t j (by omega)
      have h2 := t (j + 1) hj
      rw [tail, sum_eq_sum_Ico_succ_bot (by omega)] at h1
      rw [tail] at h2
      rwa [h2, add_zero] at h1
  obtain ⟨i', hi', j', hj', ne'⟩ := γ0
  obtain ⟨J, rfl⟩ : ∃ J', J = J' + 1 := ⟨J - 1, by omega⟩
  refine min J (by omega) (fun i => tail (α i) (J + 1)) ⟨⟨i', hi', j', by omega, ne'⟩, ?_⟩
  filter_upwards [rel] with n hn
  set E := d.comb (fun i => tail (α i) (J + 1)) (J + 1) n with hE
  -- `E(n,k+1) = E(n,k)`
  have step : ∀ k, E (k + 1) = E k := by
    intro k
    have h1 := split d α (J + 1) n k
    rw [hn k, sum_eq_zero fun i hi => ?_, zero_add] at h1
    · exact sub_eq_zero.mp h1.symm
    · rw [A0 i (by simpa [Nat.lt_succ_iff] using hi)]; simp
  have far : ∀ (k : ℤ) (m : ℕ), E (k + m) = E k := by
    intro k m
    induction m with
    | zero => simp
    | succ m ih => rw [← ih, ← step (k + m)]; congr 1; push_cast; ring
  obtain ⟨B, hB⟩ := comb_large d (fun i => tail (α i) (J + 1)) (J + 1) n
  intro k
  change E k = 0
  rw [← far k (B - k).toNat]
  exact hB _ (by omega)

/-! ### Step 5: the sum -/

omit [CharZero K] in
lemma comb_finite (γ : ℕ → ℕ → K[X]) (J n : ℕ) : (Function.support (d.comb γ J n)).Finite := by
  obtain ⟨B, hB⟩ := comb_large d γ J n
  refine (Set.finite_Ico (-(J : ℤ)) B).subset fun k hk => ?_
  constructor <;> by_contra h
  · refine hk (sum_eq_zero fun i _ => sum_eq_zero fun j hj => ?_)
    rw [F_neg d _ (by simp only [mem_range] at hj; omega), mul_zero]
  · exact hk (hB k (by omega))

omit [CharZero K] in
theorem summed (A : ℕ → K[X]) (γ : ℕ → ℕ → K[X]) (J n : ℕ)
    (eq : ∀ k : ℤ, ∑ i ∈ range (d.I + 1), (A i).eval (n : K) * d.F (n + i) k =
      d.comb γ J n (k + 1) - d.comb γ J n k) :
    ∑ i ∈ range (d.I + 1), (A i).eval (n : K) * d.S (n + i) = 0 := by
  have fin := comb_finite d γ J n
  have fin1 : (Function.support fun k : ℤ => d.comb γ J n (k + 1)).Finite :=
    fin.preimage (f := fun k : ℤ => k + 1) (add_left_injective 1).injOn
  calc _ = ∑ i ∈ range (d.I + 1), ∑ᶠ k : ℤ, (A i).eval (n : K) * d.F (n + i) k :=
        sum_congr rfl fun i _ => mul_finsum' _ _ (F_finite d (n + i))
    _ = ∑ᶠ k : ℤ, ∑ i ∈ range (d.I + 1), (A i).eval (n : K) * d.F (n + i) k :=
        (finsum_sum_comm _ _ fun i _ => (F_finite d (n + i)).subset fun k hk h => hk (by
          simp [h])).symm
    _ = ∑ᶠ k : ℤ, (d.comb γ J n (k + 1) - d.comb γ J n k) := finsum_congr eq
    _ = 0 := by
        rw [finsum_sub_distrib fin1 fin, sub_eq_zero]
        exact finsum_comp_equiv (Equiv.addRight (1 : ℤ)) (f := d.comb γ J n)

/-- comb.hypergeometric.zeilberger.proof. For every term of the family: only finitely many
`F(n,k)` are not 0; (a) and (b) hold with one choice of `A_0, …, A_I`, not all 0, where
`G(n,k) = ∑ β_{ij}(n) F(n+i,k+j)` is a finite sum over `0 ≤ i ≤ I` and `0 ≤ j < J`. -/
theorem certificate (d : Data K ι κ) :
    (∀ n, (Function.support (d.F n)).Finite) ∧
    ∃ A : ℕ → K[X], (∃ i ≤ d.I, A i ≠ 0) ∧
      (∃ (J : ℕ) (β : ℕ → ℕ → K[X]) (G : ℕ → ℤ → K),
        (∀ n k, G n k = ∑ i ∈ range (d.I + 1), ∑ j ∈ range J,
          (β i j).eval (n : K) * d.F (n + i) (k + j)) ∧
        ∀ᶠ n : ℕ in atTop, ∀ k : ℤ, ∑ i ∈ range (d.I + 1), (A i).eval (n : K) * d.F (n + i) k =
          G n (k + 1) - G n k) ∧
      ∀ᶠ n : ℕ in atTop, ∑ i ∈ range (d.I + 1), (A i).eval (n : K) * d.S (n + i) = 0 := by
  classical
  refine ⟨F_finite d, ?_⟩
  have ex := relation d
  obtain ⟨α, hα⟩ := Nat.find_spec ex
  set J := Nat.find ex
  have A0 := shortest d hα fun J' hJ' γ h => Nat.find_min ex hJ' ⟨γ, h⟩
  -- Step 4: `G = -∑ γ_{ij} F(n+i,k+j)`
  set β : ℕ → ℕ → K[X] := fun i j => -tail (α i) J j
  have neg : ∀ n k, d.comb β J n k = -d.comb (fun i => tail (α i) J) J n k := fun n k => by
    simp [Data.comb, β]
  have eq : ∀ᶠ n : ℕ in atTop, ∀ k : ℤ,
      ∑ i ∈ range (d.I + 1), (∑ j ∈ range (J + 1), α i j).eval (n : K) * d.F (n + i) k =
        d.comb β J n (k + 1) - d.comb β J n k := by
    filter_upwards [hα.2] with n hn k
    have := split d α J n k
    rw [hn k] at this
    rw [neg, neg]; linear_combination -this
  refine ⟨fun i => ∑ j ∈ range (J + 1), α i j, A0, ⟨J, β, d.comb β J, fun _ _ => rfl, eq⟩, ?_⟩
  filter_upwards [eq] with n hn
  exact summed d _ β J n hn

end

/-! ### The example of the statement -/

/-- `C(n,k)² C(n+k,k)² = (n+k)!²/(k!⁴ (n-k)!²)` as a member of the family. -/
def squares : Data ℚ (Fin 2) (Fin 4 ⊕ Fin 2) where
  P := 1
  P0 := one_ne_zero
  x := 1
  x0 := one_ne_zero
  a := fun _ => 1
  b := fun _ => 1
  c := fun _ => 0
  ha := fun _ => le_rfl
  u := Sum.elim (fun _ => 0) (fun _ => 1)
  v := Sum.elim (fun _ => 1) (fun _ => -1)
  w := fun _ => 0
  j₀ := Sum.inl 0
  hj₀ := ⟨rfl, rfl, rfl⟩
  j₁ := Sum.inr 0
  hj₁ := by simp

/-- The term of the example, and the bound 8 for the length. -/
theorem example_squares : squares.I = 8 ∧
    ∀ n k : ℕ, squares.F n k = (n.choose k : ℚ) ^ 2 * ((n + k).choose k : ℚ) ^ 2 := by
  refine ⟨by simp [Data.I, squares], fun n k => ?_⟩
  have h := T_eq n k
  rw [T_nat] at h
  push_cast at h
  rw [← mul_pow, h]
  have e : ((n : ℤ) + -(k : ℤ)) = n - k := by ring
  have f : ((n : ℤ) + k).toNat = n + k := by omega
  simp [Data.F, squares, fact, Fintype.prod_sum_type, e, f, show ¬(k : ℤ) < 0 by omega]
  ring

end
end Arche.Lessons.Hypergeometric.Zeilberger
