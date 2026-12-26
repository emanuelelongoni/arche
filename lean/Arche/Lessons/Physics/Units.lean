import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Quantities, units and the laws that do not depend on them

The definitions follow `phys.observers.units`. A dimension is a list of `b` real numbers, a change
of units is a list of `b` positive real numbers, and a quantity of dimension `a` has its number
multiplied by `λ^a = λ₁^a₁ ⋯ λ_b^a_b`. A lambda is written `l` here.
-/

open Matrix Module

namespace Arche.Lessons.Physics.Units

/-- All entries of the list are positive. -/
def Positive {k : ℕ} (x : Fin k → ℝ) : Prop := ∀ i, 0 < x i

/-- `x^c = x₁^c₁ ⋯ x_k^c_k`. With a change of units `l` and a dimension `a` this is `λ^a`; with a
list of numbers `p` and exponents `c` it is the product `p₁^c₁ ⋯ p_m^c_m`. -/
noncomputable def power {k : ℕ} (x c : Fin k → ℝ) : ℝ := ∏ i, x i ^ c i

/-- The numbers `x₁, …, x_n` of quantities with the dimensions `a₁, …, a_n` after the change of
units `l`: the `i`-th number becomes `λ^(a_i) x_i`. -/
noncomputable def rescale {n b : ℕ} (a : Fin n → Fin b → ℝ) (l : Fin b → ℝ) (x : Fin n → ℝ) :
    Fin n → ℝ := fun i => power l (a i) * x i

/-- A relation independent of units: a set `R` of lists of positive numbers such that, for every
change of units, a list lies in `R` exactly if the changed list does. -/
def IndependentOfUnits {n b : ℕ} (a : Fin n → Fin b → ℝ) (R : Set (Fin n → ℝ)) : Prop :=
  ∀ l, Positive l → ∀ x, Positive x → (x ∈ R ↔ rescale a l x ∈ R)

/-- A law independent of units, by which quantities of the dimensions `a₁, …, a_m` determine a
quantity of the dimension `d`: `f` takes positive values at positive lists, and
`f(λ^(a₁) p₁, …, λ^(a_m) p_m) = λ^d f(p₁, …, p_m)`. -/
def IsLaw {m b : ℕ} (a : Fin m → Fin b → ℝ) (d : Fin b → ℝ) (f : (Fin m → ℝ) → ℝ) : Prop :=
  (∀ p, Positive p → 0 < f p) ∧
    ∀ p, Positive p → ∀ l, Positive l → f (rescale a l p) = power l d * f p

/-! ### Powers and logarithms -/

lemma power_pos {k : ℕ} {x : Fin k → ℝ} (hx : Positive x) (c : Fin k → ℝ) : 0 < power x c :=
  Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hx i) _

lemma positive_exp {k : ℕ} (u : Fin k → ℝ) : Positive fun i => Real.exp (u i) :=
  fun _ => Real.exp_pos _

lemma positive_rescale {n b : ℕ} (a : Fin n → Fin b → ℝ) {l : Fin b → ℝ} (hl : Positive l)
    {x : Fin n → ℝ} (hx : Positive x) : Positive (rescale a l x) :=
  fun i => mul_pos (power_pos hl _) (hx i)

/-- Powers become multiples: `(e^u)^c = e^(c · u)`. -/
lemma power_exp {k : ℕ} (u c : Fin k → ℝ) :
    power (fun i => Real.exp (u i)) c = Real.exp (c ⬝ᵥ u) := by
  simp only [power, dotProduct, Real.exp_sum]
  exact Finset.prod_congr rfl fun i _ => by rw [← Real.exp_mul, mul_comm]

lemma exp_log_list {k : ℕ} {x : Fin k → ℝ} (hx : Positive x) :
    (fun i => Real.exp (Real.log (x i))) = x := funext fun i => Real.exp_log (hx i)

/-- `log (x^c) = c · log x`. -/
lemma log_power {k : ℕ} {x : Fin k → ℝ} (hx : Positive x) (c : Fin k → ℝ) :
    Real.log (power x c) = c ⬝ᵥ fun i => Real.log (x i) := by
  conv_lhs => rw [← exp_log_list hx]
  rw [power_exp, Real.log_exp]

lemma power_mul {k : ℕ} {x y : Fin k → ℝ} (hx : Positive x) (hy : Positive y) (c : Fin k → ℝ) :
    power (fun i => x i * y i) c = power x c * power y c := by
  simp only [power, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => Real.mul_rpow (hx i).le (hy i).le

/-- `∏ (λ^(a_i))^(c_i) = λ^(∑ c_i a_i)`. -/
lemma power_power {n b : ℕ} (a : Fin n → Fin b → ℝ) (c : Fin n → ℝ) {l : Fin b → ℝ}
    (hl : Positive l) : power (fun i => power l (a i)) c = power l (∑ i, c i • a i) := by
  have h (d : Fin b → ℝ) : power l d = Real.exp (d ⬝ᵥ fun j => Real.log (l j)) := by
    rw [← log_power hl, Real.exp_log (power_pos hl d)]
  simp only [h, power_exp]
  congr 1
  simp [dotProduct, Finset.sum_mul, Finset.mul_sum, Finset.sum_apply]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

/-! ### Linear equations -/

/-- A system of linear equations with linearly independent rows can be solved for every right side:
the rank of the rows is the rank of the columns, so the columns span everything. -/
lemma solve {m b : ℕ} {a : Fin m → Fin b → ℝ} (ha : LinearIndependent ℝ a) (y : Fin m → ℝ) :
    ∃ μ : Fin b → ℝ, ∀ i, a i ⬝ᵥ μ = y i := by
  have hr : (Matrix.of a).rank = Fintype.card (Fin m) := LinearIndependent.rank_matrix ha
  have ht : LinearMap.range (Matrix.of a).mulVecLin = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [Matrix.finrank_range_mulVecLin, hr]; simp)
  obtain ⟨μ, hμ⟩ := LinearMap.range_eq_top.1 ht y
  exact ⟨μ, fun i => congrFun hμ i⟩

/-! ### A law without a choice -/

/-- Step 1. Some change of units gives the factors `λ^(a_i)` any prescribed positive values. -/
lemma prescribe {m b : ℕ} {a : Fin m → Fin b → ℝ} (ha : LinearIndependent ℝ a) {p : Fin m → ℝ}
    (hp : Positive p) : ∃ l, Positive l ∧ ∀ i, power l (a i) = p i := by
  obtain ⟨μ, hμ⟩ := solve ha fun i => Real.log (p i)
  exact ⟨_, positive_exp μ, fun i => by rw [power_exp, hμ, Real.exp_log (hp i)]⟩

/-- Step 1. Units in which all the given quantities have the number `1`. -/
lemma units_one {m b : ℕ} {a : Fin m → Fin b → ℝ} (ha : LinearIndependent ℝ a) {p : Fin m → ℝ}
    (hp : Positive p) : ∃ l, Positive l ∧ ∀ i, power l (a i) * p i = 1 := by
  obtain ⟨l, hl, h⟩ := prescribe ha (p := fun i => (p i)⁻¹) fun i => inv_pos.2 (hp i)
  exact ⟨l, hl, fun i => by rw [h, inv_mul_cancel₀ (hp i).ne']⟩

/-- Step 2. If there is a law, the dimension of the result is a linear combination of the others. -/
lemma combination_of_law {m b : ℕ} {a : Fin m → Fin b → ℝ} (ha : LinearIndependent ℝ a)
    {d : Fin b → ℝ} {f : (Fin m → ℝ) → ℝ} (hf : IsLaw a d f) :
    ∃ c : Fin m → ℝ, d = ∑ i, c i • a i := by
  by_contra hd
  have hspan : d ∉ Submodule.span ℝ (Set.range a) := fun h => by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 h
    exact hd ⟨c, hc.symm⟩
  have hind : LinearIndependent ℝ (Fin.cons d a : Fin (m + 1) → Fin b → ℝ) :=
    linearIndependent_finCons.2 ⟨ha, hspan⟩
  obtain ⟨l, hl, h⟩ := prescribe hind (p := Fin.cons 2 fun _ => 1)
    (fun i => by refine Fin.cases ?_ (fun j => ?_) i <;> simp)
  have h2 : power l d = 2 := by simpa using h 0
  have h1 (i : Fin m) : power l (a i) = 1 := by simpa using h i.succ
  have hone : Positive fun _ : Fin m => (1 : ℝ) := fun _ => one_pos
  have key := hf.2 _ hone l hl
  have same : rescale a l (fun _ => 1) = fun _ => 1 := funext fun i => by simp [rescale, h1]
  rw [same, h2] at key
  linarith [hf.1 _ hone]

/-- Step 3. One value tells all. -/
lemma law_eq {m b : ℕ} {a : Fin m → Fin b → ℝ} (ha : LinearIndependent ℝ a)
    {d : Fin b → ℝ} {f : (Fin m → ℝ) → ℝ} (hf : IsLaw a d f) {c : Fin m → ℝ}
    (hc : d = ∑ i, c i • a i) {p : Fin m → ℝ} (hp : Positive p) :
    f p = f (fun _ => 1) * power p c := by
  obtain ⟨l, hl, h⟩ := units_one ha hp
  have hone : rescale a l p = fun _ => 1 := funext h
  have hfac : power l d * power p c = 1 := by
    rw [hc, ← power_power a c hl, ← power_mul (fun i => power_pos hl _) hp]
    rw [show (fun i => power l (a i) * p i) = fun _ => 1 from funext h]
    simp [power]
  have law := hf.2 p hp l hl
  rw [hone] at law
  rw [law]
  linear_combination (-f p) * hfac

/-- Step 4. Each such formula is a law independent of units. -/
lemma formula_isLaw {m b : ℕ} (a : Fin m → Fin b → ℝ) (c : Fin m → ℝ) {C : ℝ} (hC : 0 < C) :
    IsLaw a (∑ i, c i • a i) fun p => C * power p c := by
  refine ⟨fun p hp => mul_pos hC (power_pos hp c), fun p hp l hl => ?_⟩
  have : power (rescale a l p) c = power l (∑ i, c i • a i) * power p c := by
    rw [← power_power a c hl, ← power_mul (fun i => power_pos hl _) hp]; rfl
  simp only [this]
  ring

/-- `phys.observers.one-constant.proof`: let the dimensions `a₁, …, a_m` be linearly independent.
(a) If `f` is a law independent of units, then `d` is a linear combination of them, and for the
coefficients `c` there is exactly one `C > 0` with `f(p) = C p₁^c₁ ⋯ p_m^c_m` for all `p`.
(b) If `d` is no linear combination, there is no law. (c) Each formula as in (a) is a law. -/
theorem one_constant {m b : ℕ} (a : Fin m → Fin b → ℝ) (ha : LinearIndependent ℝ a)
    (d : Fin b → ℝ) :
    (∀ f, IsLaw a d f → (∃ c : Fin m → ℝ, d = ∑ i, c i • a i) ∧
      ∀ c : Fin m → ℝ, d = ∑ i, c i • a i →
        ∃! C : ℝ, 0 < C ∧ ∀ p, Positive p → f p = C * power p c) ∧
    ((¬∃ c : Fin m → ℝ, d = ∑ i, c i • a i) → ¬∃ f, IsLaw a d f) ∧
    (∀ c : Fin m → ℝ, d = ∑ i, c i • a i → ∀ C : ℝ, 0 < C → IsLaw a d fun p => C * power p c) := by
  refine ⟨fun f hf => ⟨combination_of_law ha hf, fun c hc => ?_⟩,
    fun hd ⟨f, hf⟩ => hd (combination_of_law ha hf), fun c hc C hC => hc ▸ formula_isLaw a c hC⟩
  have hone : Positive fun _ : Fin m => (1 : ℝ) := fun _ => one_pos
  refine ⟨f fun _ => 1, ⟨hf.1 _ hone, fun p hp => law_eq ha hf hc hp⟩, fun C hC => ?_⟩
  have := hC.2 _ hone
  simpa [power] using this.symm

/-! ### Buckingham's theorem -/

/-- The space `K` of all `c` with `c₁a₁ + ⋯ + c_n a_n = 0`. -/
def relations {n b : ℕ} (a : Fin n → Fin b → ℝ) : Submodule ℝ (Fin n → ℝ) where
  carrier := {c | ∑ i, c i • a i = 0}
  zero_mem' := by simp
  add_mem' {c c'} h h' := by
    simp only [Set.mem_ofPred_eq] at *
    simp [add_smul, Finset.sum_add_distrib, h, h']
  smul_mem' t c h := by
    simp only [Set.mem_ofPred_eq] at *
    simp [mul_smul, ← Finset.smul_sum, h]

/-- The list `(Π₁(x), …, Π_k(x))` of the products with the exponents `c¹, …, c^k`. -/
noncomputable def products {n k : ℕ} (c : Fin k → Fin n → ℝ) (x : Fin n → ℝ) : Fin k → ℝ :=
  fun j => power x (c j)

/-- `W`, the image of `μ ↦ (a₁ · μ, …, a_n · μ)`. -/
noncomputable def shifts {n b : ℕ} (a : Fin n → Fin b → ℝ) : Submodule ℝ (Fin n → ℝ) :=
  LinearMap.range (Matrix.of a).mulVecLin

lemma mem_shifts {n b : ℕ} (a : Fin n → Fin b → ℝ) (w : Fin n → ℝ) :
    w ∈ shifts a ↔ ∃ μ : Fin b → ℝ, ∀ i, w i = a i ⬝ᵥ μ :=
  ⟨fun ⟨μ, h⟩ => ⟨μ, fun i => (congrFun h i).symm⟩, fun ⟨μ, h⟩ => ⟨μ, funext fun i => (h i).symm⟩⟩

/-- `dim W = r`. -/
lemma finrank_shifts {n b : ℕ} (a : Fin n → Fin b → ℝ) :
    finrank ℝ (shifts a) = finrank ℝ (Submodule.span ℝ (Set.range a)) :=
  (Matrix.finrank_range_mulVecLin _).trans (Matrix.finrank_span_range_row (Matrix.of a)).symm

/-- Step 1. `x` and `y` become each other by a change of units exactly if `log y - log x ∈ W`. -/
lemma change_iff {n b : ℕ} (a : Fin n → Fin b → ℝ) {x y : Fin n → ℝ} (hx : Positive x)
    (hy : Positive y) : (∃ l, Positive l ∧ rescale a l x = y) ↔
      (fun i => Real.log (y i) - Real.log (x i)) ∈ shifts a := by
  rw [mem_shifts]
  constructor
  · rintro ⟨l, hl, rfl⟩
    refine ⟨fun j => Real.log (l j), fun i => ?_⟩
    rw [rescale, Real.log_mul (power_pos hl _).ne' (hx i).ne', log_power hl]
    ring
  · rintro ⟨μ, hμ⟩
    refine ⟨_, positive_exp μ, funext fun i => ?_⟩
    rw [rescale, power_exp, ← hμ i, Real.exp_sub, Real.exp_log (hx i), Real.exp_log (hy i)]
    exact div_mul_cancel₀ _ (hx i).ne'

/-- Step 2. `c · Aμ = (c₁a₁ + ⋯ + c_n a_n) · μ`. -/
lemma dot_shift {n b : ℕ} (a : Fin n → Fin b → ℝ) (c : Fin n → ℝ) (μ : Fin b → ℝ) :
    (c ⬝ᵥ fun i => a i ⬝ᵥ μ) = (∑ i, c i • a i) ⬝ᵥ μ := by
  have h : c ᵥ* Matrix.of a = ∑ i, c i • a i := Matrix.vecMul_eq_sum c (Matrix.of a)
  rw [← h, ← Matrix.dotProduct_mulVec]; rfl

/-- Step 2. `K = W^⊥`. -/
lemma mem_relations_iff {n b : ℕ} (a : Fin n → Fin b → ℝ) (c : Fin n → ℝ) :
    c ∈ relations a ↔ ∀ w ∈ shifts a, c ⬝ᵥ w = 0 := by
  constructor
  · rintro (h : ∑ i, c i • a i = 0) w hw
    obtain ⟨μ, hμ⟩ := (mem_shifts a w).1 hw
    rw [funext hμ, dot_shift, h, zero_dotProduct]
  · intro h
    refine dotProduct_self_eq_zero.1 ?_
    rw [← dot_shift]
    exact h _ ((mem_shifts a _).2 ⟨_, fun _ => rfl⟩)

/-- The solutions of `Mv = 0` have the dimension `n - rank M`. -/
lemma finrank_ker {n k : ℕ} (M : Matrix (Fin k) (Fin n) ℝ) :
    finrank ℝ (LinearMap.ker M.mulVecLin) + M.rank = n := by
  have := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rwa [finrank_fin_fun, Matrix.finrank_range_mulVecLin, add_comm] at this

/-- Step 2. `dim K = n - r`. -/
lemma finrank_relations {n b : ℕ} (a : Fin n → Fin b → ℝ) :
    finrank ℝ (relations a) + finrank ℝ (Submodule.span ℝ (Set.range a)) = n := by
  have hK : relations a = LinearMap.ker (Matrix.of a)ᵀ.mulVecLin := by
    ext c
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose, Matrix.vecMul_eq_sum]
    rfl
  have h := finrank_ker (Matrix.of a)ᵀ
  rwa [Matrix.rank_transpose, ← hK, ← Matrix.finrank_span_range_row] at h

section Basis

variable {n b k : ℕ} {a : Fin n → Fin b → ℝ} (c : Basis (Fin k) ℝ (relations a))

lemma independent_rows : LinearIndependent ℝ fun j => (c j : Fin n → ℝ) :=
  c.linearIndependent.map' (relations a).subtype (Submodule.ker_subtype _)

/-- Step 2. `W = K^⊥`, tested on a basis of `K`: both sides have the dimension `r`. -/
lemma mem_shifts_iff (v : Fin n → ℝ) : v ∈ shifts a ↔ ∀ j, (c j : Fin n → ℝ) ⬝ᵥ v = 0 := by
  let M : Matrix (Fin k) (Fin n) ℝ := Matrix.of fun j => (c j : Fin n → ℝ)
  have hM (v) : v ∈ LinearMap.ker M.mulVecLin ↔ ∀ j, (c j : Fin n → ℝ) ⬝ᵥ v = 0 := by
    rw [LinearMap.mem_ker]; exact funext_iff
  have hle : shifts a ≤ LinearMap.ker M.mulVecLin := fun w hw =>
    (hM w).2 fun j => (mem_relations_iff a _).1 (c j).2 w hw
  have hr : M.rank = k := by
    simpa using LinearIndependent.rank_matrix (M := M) (independent_rows c)
  have hk : finrank ℝ (relations a) = k := by simpa using finrank_eq_card_basis c
  have heq : shifts a = LinearMap.ker M.mulVecLin := Submodule.eq_of_le_of_finrank_eq hle (by
    have h1 := finrank_ker M
    have h2 := finrank_relations a
    rw [finrank_shifts]; omega)
  rw [heq, hM]

/-- Step 3. Two lists have the same pure numbers exactly if they differ by a change of units. -/
lemma same_products_iff {x y : Fin n → ℝ} (hx : Positive x) (hy : Positive y) :
    (∃ l, Positive l ∧ rescale a l x = y) ↔
      ∀ j, power x (c j : Fin n → ℝ) = power y (c j : Fin n → ℝ) := by
  rw [change_iff a hx hy, mem_shifts_iff c]
  refine forall_congr' fun j => ?_
  have : (fun i => Real.log (y i) - Real.log (x i)) =
    (fun i => Real.log (y i)) - fun i => Real.log (x i) := rfl
  rw [this, dotProduct_sub, ← log_power hx, ← log_power hy, sub_eq_zero]
  exact ⟨fun h => (Real.log_injOn_pos (power_pos hy _) (power_pos hx _) h).symm, fun h => by rw [h]⟩

/-- Step 4. The pure numbers take any positive values, independently of each other. -/
lemma products_onto {p : Fin k → ℝ} (hp : Positive p) :
    ∃ x, Positive x ∧ ∀ j, power x (c j : Fin n → ℝ) = p j := by
  obtain ⟨u, hu⟩ := solve (independent_rows c) fun j => Real.log (p j)
  exact ⟨_, positive_exp u, fun j => by rw [power_exp, hu, Real.exp_log (hp j)]⟩

end Basis

/-- `phys.observers.pi.proof` (Buckingham's theorem). Let `r` be the dimension of the span of
`a₁, …, a_n`. Then `dim K = n - r`, and for every basis `c¹, …, c^(n-r)` of `K`:
(a) each `Π_k` has the same value in all units, and `x`, `y` become each other by a change of units
if and only if all `Π_k` agree; (b) the `Π_k` take any prescribed positive values;
(c) `R` is independent of units if and only if it is described by a set `S` of lists of `n - r`
positive numbers, and then there is only one such `S`. -/
theorem buckingham {n b : ℕ} (a : Fin n → Fin b → ℝ) (r : ℕ)
    (hr : r = finrank ℝ (Submodule.span ℝ (Set.range a))) :
    r ≤ n ∧ finrank ℝ (relations a) = n - r ∧
    ∀ c : Basis (Fin (n - r)) ℝ (relations a),
      let Pi : (Fin n → ℝ) → Fin (n - r) → ℝ := products fun k => (c k : Fin n → ℝ)
      ((∀ k x l, Positive x → Positive l → Pi (rescale a l x) k = Pi x k) ∧
        ∀ x y, Positive x → Positive y →
          ((∃ l, Positive l ∧ rescale a l x = y) ↔ ∀ k, Pi x k = Pi y k)) ∧
      (∀ p, Positive p → ∃ x, Positive x ∧ ∀ k, Pi x k = p k) ∧
      ∀ R : Set (Fin n → ℝ), (∀ x ∈ R, Positive x) →
        (IndependentOfUnits a R ↔
          ∃ S : Set (Fin (n - r) → ℝ), (∀ p ∈ S, Positive p) ∧
            ∀ x, Positive x → (x ∈ R ↔ Pi x ∈ S)) ∧
        (IndependentOfUnits a R →
          ∃! S : Set (Fin (n - r) → ℝ), (∀ p ∈ S, Positive p) ∧
            ∀ x, Positive x → (x ∈ R ↔ Pi x ∈ S)) := by
  have hdim := finrank_relations a
  rw [← hr] at hdim
  refine ⟨by omega, by omega, fun c => ?_⟩
  intro Pi
  have hsame (x y) (hx : Positive x) (hy : Positive y) :
      (∃ l, Positive l ∧ rescale a l x = y) ↔ ∀ k, Pi x k = Pi y k := same_products_iff c hx hy
  have hpure (k x l) (hx : Positive x) (hl : Positive l) : Pi (rescale a l x) k = Pi x k :=
    ((hsame x _ hx (positive_rescale a hl hx)).1 ⟨l, hl, rfl⟩ k).symm
  have honto (p) (hp : Positive p) : ∃ x, Positive x ∧ ∀ k, Pi x k = p k := products_onto c hp
  refine ⟨⟨hpure, hsame⟩, honto, fun R hR => ?_⟩
  -- Step 5
  have back : IndependentOfUnits a R →
      ∃! S : Set (Fin (n - r) → ℝ), (∀ p ∈ S, Positive p) ∧
        ∀ x, Positive x → (x ∈ R ↔ Pi x ∈ S) := by
    intro hind
    refine ⟨{p | ∃ x ∈ R, Pi x = p}, ⟨?_, fun y hy => ⟨fun h => ⟨y, h, rfl⟩, ?_⟩⟩, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩ k
      exact power_pos (hR x hx) _
    · rintro ⟨x, hx, hxy⟩
      obtain ⟨l, hl, rfl⟩ := (hsame x y (hR x hx) hy).2 (congrFun hxy)
      exact (hind l hl x (hR x hx)).1 hx
    · rintro S ⟨hS, hdesc⟩
      ext p
      constructor
      · intro hp
        obtain ⟨x, hx, hxp⟩ := honto p (hS p hp)
        exact ⟨x, (hdesc x hx).2 (funext hxp ▸ hp), funext hxp⟩
      · rintro ⟨x, hx, rfl⟩
        exact (hdesc x (hR x hx)).1 hx
  refine ⟨⟨fun h => (back h).exists, ?_⟩, back⟩
  rintro ⟨S, -, hdesc⟩ l hl x hx
  rw [hdesc x hx, hdesc _ (positive_rescale a hl hx), funext fun k => hpure k x l hx hl]

/-! ### The pendulum -/

/-- The dimensions of `l`, `m`, `g`; the base units are the metre, the second, the kilogram. -/
def pendulum : Fin 3 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 0, 1], ![1, -2, 0]]

lemma pendulum_independent : LinearIndependent ℝ pendulum := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  have h2 := congrFun hc 2
  simp [Fin.sum_univ_three, pendulum] at h0 h1 h2
  intro i
  fin_cases i <;> simp <;> linarith

lemma pendulum_time : (![0, 1, 0] : Fin 3 → ℝ) = ∑ i, (![1 / 2, 0, -1 / 2] : Fin 3 → ℝ) i • pendulum i := by
  ext j
  fin_cases j <;> norm_num [Fin.sum_univ_three, pendulum]

lemma sqrt_div_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    √(x / y) = x ^ (1 / 2 : ℝ) * y ^ (-1 / 2 : ℝ) := by
  rw [Real.sqrt_eq_rpow, Real.div_rpow hx.le hy.le, div_eq_mul_inv, ← Real.rpow_neg hy.le]
  norm_num

lemma pendulum_power {l m g : ℝ} (hl : 0 < l) (hg : 0 < g) :
    power ![l, m, g] ![1 / 2, 0, -1 / 2] = √(l / g) := by
  rw [sqrt_div_eq hl hg]; simp [power, Fin.prod_univ_three]

/-- `phys.observers.eg-pendulum`. `D` is the set of possible angles, and `T α ![l, m, g]` is the
time of a full swing. The angle is a pure number, so for each fixed `α` this is a law independent of
units for `l`, `m`, `g`. Then `T = C(α) √(l/g)`; the mass has no influence; four times the length
takes twice the time; and every positive function `C` of the angle gives a law, so units cannot say
how the time depends on the angle. -/
theorem pendulum_law (D : Set ℝ) :
    (∀ l : Fin 3 → ℝ, power l 0 = 1) ∧
    (∀ T : ℝ → (Fin 3 → ℝ) → ℝ, (∀ α ∈ D, IsLaw pendulum ![0, 1, 0] (T α)) →
      (∃ C : ℝ → ℝ, ∀ α ∈ D, 0 < C α ∧ ∀ l m g : ℝ, 0 < l → 0 < m → 0 < g →
        T α ![l, m, g] = C α * √(l / g)) ∧
      (∀ α ∈ D, ∀ l m m' g : ℝ, 0 < l → 0 < m → 0 < m' → 0 < g →
        T α ![l, m, g] = T α ![l, m', g]) ∧
      ∀ α ∈ D, ∀ l m g : ℝ, 0 < l → 0 < m → 0 < g →
        T α ![4 * l, m, g] = 2 * T α ![l, m, g]) ∧
    ∀ C : ℝ → ℝ, (∀ α ∈ D, 0 < C α) → ∃ T : ℝ → (Fin 3 → ℝ) → ℝ, ∀ α ∈ D,
      IsLaw pendulum ![0, 1, 0] (T α) ∧ ∀ l m g : ℝ, 0 < l → 0 < m → 0 < g →
        T α ![l, m, g] = C α * √(l / g) := by
  refine ⟨fun l => by simp [power], fun T hT => ?_, fun C hC => ?_⟩
  · have key : ∀ α ∈ D, ∃ C, 0 < C ∧ ∀ l m g : ℝ, 0 < l → 0 < m → 0 < g →
        T α ![l, m, g] = C * √(l / g) := by
      intro α hα
      obtain ⟨C, ⟨hC, h⟩, -⟩ := ((one_constant pendulum pendulum_independent _).1 (T α)
        (hT α hα)).2 _ pendulum_time
      refine ⟨C, hC, fun l m g hl hm hg => ?_⟩
      rw [h _ (by intro i; fin_cases i <;> simpa), pendulum_power hl hg]
    choose! C hC using key
    refine ⟨⟨C, hC⟩, fun α hα l m m' g hl hm hm' hg => ?_, fun α hα l m g hl hm hg => ?_⟩
    · rw [(hC α hα).2 l m g hl hm hg, (hC α hα).2 l m' g hl hm' hg]
    · rw [(hC α hα).2 _ m g (by positivity) hm hg, (hC α hα).2 l m g hl hm hg, mul_div_assoc,
        Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      ring
  · refine ⟨fun α p => C α * power p ![1 / 2, 0, -1 / 2], fun α hα =>
      ⟨(one_constant pendulum pendulum_independent _).2.2 _ pendulum_time _ (hC α hα),
        fun l m g hl hm hg => ?_⟩⟩
    simp only [pendulum_power hl hg]

/-! ### Two lengths -/

/-- The dimensions of two lengths, with one base unit. -/
def lengths : Fin 2 → Fin 1 → ℝ := ![![1], ![1]]

lemma sum_isLaw : IsLaw lengths ![1] fun p => p 0 + p 1 := by
  refine ⟨fun p hp => add_pos (hp 0) (hp 1), fun p _ l _ => ?_⟩
  simp [rescale, lengths, power]
  ring

/-- `phys.observers.false-any-formula.witness`: `f(l, d) = l + d` is a law independent of units,
`l¹d⁰ = l` has the dimension of a length, but `f(1,1) = 2` and `f(1,2) = 3`, so `f` is not `C l`.
Hence the claim is false. Moreover the dimensions of `l` and `d` are not independent, `d / l` is a
pure number, and `f(l, d) = l (1 + d/l)`. -/
theorem two_lengths :
    (IsLaw lengths ![1] (fun p => p 0 + p 1) ∧
      (![1] : Fin 1 → ℝ) = ∑ i, (![1, 0] : Fin 2 → ℝ) i • lengths i ∧
      (∀ l d : ℝ, power ![l, d] ![1, 0] = l) ∧
      ¬∃ C : ℝ, ∀ p, Positive p → p 0 + p 1 = C * power p ![1, 0]) ∧
    (¬∀ (m b : ℕ) (a : Fin m → Fin b → ℝ) (d : Fin b → ℝ) (f : (Fin m → ℝ) → ℝ) (c : Fin m → ℝ),
      IsLaw a d f → d = ∑ i, c i • a i → ∃ C : ℝ, ∀ p, Positive p → f p = C * power p c) ∧
    ¬LinearIndependent ℝ lengths ∧
    (∀ p l, Positive p → Positive l →
      rescale lengths l p 1 / rescale lengths l p 0 = p 1 / p 0) ∧
    ∀ l d : ℝ, 0 < l → 0 < d → l + d = l * (1 + d / l) := by
  have hdim : (![1] : Fin 1 → ℝ) = ∑ i, (![1, 0] : Fin 2 → ℝ) i • lengths i := by
    ext j; fin_cases j; simp [lengths]
  have hpow (l d : ℝ) : power ![l, d] ![1, 0] = l := by simp [power]
  have hno : ¬∃ C : ℝ, ∀ p : Fin 2 → ℝ, Positive p → p 0 + p 1 = C * power p ![1, 0] := by
    rintro ⟨C, h⟩
    have h1 := h ![1, 1] (by intro i; fin_cases i <;> simp)
    have h2 := h ![1, 2] (by intro i; fin_cases i <;> simp)
    rw [hpow] at h1 h2
    norm_num at h1 h2
    linarith
  refine ⟨⟨sum_isLaw, hdim, hpow, hno⟩, fun h => hno (h 2 1 _ _ _ _ sum_isLaw hdim), fun h => ?_,
    fun p l hp hl => ?_, fun l d hl _ => by field_simp⟩
  · exact absurd (h.injective (show lengths 0 = lengths 1 by simp [lengths])) (by decide)
  · have := power_pos hl ![1]
    have := hp 0
    simp only [rescale, lengths, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp

/-! ### Planets -/

/-- The dimensions of `r` and `g_r`; the base units are the metre and the second. -/
def orbit : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![1, -2]]

lemma orbit_independent : LinearIndependent ℝ orbit := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  simp [Fin.sum_univ_two, orbit] at h0 h1
  intro i
  fin_cases i <;> simp <;> linarith

lemma orbit_time : (![0, 1] : Fin 2 → ℝ) = ∑ i, (![1 / 2, -1 / 2] : Fin 2 → ℝ) i • orbit i := by
  ext j
  fin_cases j <;> norm_num [Fin.sum_univ_two, orbit]

/-- Step 1. `T = C √(r / g_r)`. -/
lemma period {T : (Fin 2 → ℝ) → ℝ} (hT : IsLaw orbit ![0, 1] T) :
    ∃ C : ℝ, 0 < C ∧ ∀ r g : ℝ, 0 < r → 0 < g → T ![r, g] = C * √(r / g) := by
  obtain ⟨C, ⟨hC, h⟩, -⟩ := ((one_constant orbit orbit_independent _).1 T hT).2 _ orbit_time
  refine ⟨C, hC, fun r g hr hg => ?_⟩
  rw [h _ (by intro i; fin_cases i <;> simpa), sqrt_div_eq hr hg]
  simp [power, Fin.prod_univ_two]

/-- `x.phys.observers.planets.solution`. (a) The period is `C √(r / g_r)`. (b) If `g_r = k / r²`,
then `T = (C / √k) r^(3/2)` and `T² / r³ = C² / k` for every body, so the quotient is the same for
two bodies. (c) If the Moon at the distance `60 R` needs `27.3` days and a satellite at the distance
`r` needs one day, then `r = 60 R / 27.3^(2/3)`, which lies between `6.59 R` and `6.67 R`. -/
theorem planets {T : (Fin 2 → ℝ) → ℝ} (hT : IsLaw orbit ![0, 1] T) :
    (∃ C : ℝ, 0 < C ∧ (∀ r g : ℝ, 0 < r → 0 < g → T ![r, g] = C * √(r / g)) ∧
      ∀ k r : ℝ, 0 < k → 0 < r → T ![r, k / r ^ 2] = C / √k * r ^ (3 / 2 : ℝ) ∧
        T ![r, k / r ^ 2] ^ 2 / r ^ 3 = C ^ 2 / k) ∧
    (∀ k r r' : ℝ, 0 < k → 0 < r → 0 < r' →
      T ![r, k / r ^ 2] ^ 2 / r ^ 3 = T ![r', k / r' ^ 2] ^ 2 / r' ^ 3) ∧
    ∀ k R r : ℝ, 0 < k → 0 < R → 0 < r → T ![60 * R, k / (60 * R) ^ 2] = 27.3 →
      T ![r, k / r ^ 2] = 1 →
        r = 60 * R / 27.3 ^ (2 / 3 : ℝ) ∧ 6.59 < r / R ∧ r / R < 6.67 := by
  obtain ⟨C, hC, h⟩ := period hT
  -- Step 2
  have h2 (k r : ℝ) (hk : 0 < k) (hr : 0 < r) :
      T ![r, k / r ^ 2] = C / √k * r ^ (3 / 2 : ℝ) := by
    have e : r / (k / r ^ 2) = r ^ 3 / k := by field_simp
    rw [h r _ hr (by positivity), e, Real.sqrt_div (by positivity), Real.sqrt_eq_rpow (r ^ 3),
      ← Real.rpow_natCast r 3, ← Real.rpow_mul hr.le]
    norm_num
    ring
  have h3 (k r : ℝ) (hk : 0 < k) (hr : 0 < r) : T ![r, k / r ^ 2] ^ 2 / r ^ 3 = C ^ 2 / k := by
    have e : (r ^ (3 / 2 : ℝ)) ^ 2 = r ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le, ← Real.rpow_natCast r 3]; norm_num
    rw [h2 k r hk hr, mul_pow, div_pow, Real.sq_sqrt hk.le, e]
    field_simp
  refine ⟨⟨C, hC, h, fun k r hk hr => ⟨h2 k r hk hr, h3 k r hk hr⟩⟩,
    fun k r r' hk hr hr' => by rw [h3 k r hk hr, h3 k r' hk hr'], ?_⟩
  -- Step 3
  intro k R r hk hR hr hM hS
  have e1 := h3 k (60 * R) hk (by positivity)
  have e2 := h3 k r hk hr
  rw [hM, ← e2, hS] at e1
  have cube : (r / (60 * R)) ^ 3 = (1 / 27.3) ^ 2 := by
    field_simp at e1 ⊢
    linarith
  set c : ℝ := (27.3 : ℝ) ^ (2 / 3 : ℝ) with hc
  have hc0 : 0 < c := by positivity
  have hc3 : c ^ 3 = 27.3 ^ 2 := by
    rw [hc, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
    norm_num
  have hq : r / (60 * R) = 1 / c := by
    refine (pow_left_inj₀ (by positivity) (by positivity) (three_ne_zero)).1 ?_
    rw [cube, div_pow, div_pow, hc3]; norm_num
  have hrc : r = 60 * R / c := by field_simp at hq ⊢; linarith
  have lo : 9 < c := lt_of_pow_lt_pow_left₀ 3 hc0.le (by rw [hc3]; norm_num)
  have hi : c < 9.1 := lt_of_pow_lt_pow_left₀ 3 (by norm_num) (by rw [hc3]; norm_num)
  have hrR : r / R = 60 / c := by rw [hrc]; field_simp
  refine ⟨hrc, ?_, ?_⟩
  · rw [hrR, lt_div_iff₀ hc0]; linarith
  · rw [hrR, div_lt_iff₀ hc0]; linarith

end Arche.Lessons.Physics.Units
