import Arche.Lessons.IsingModel.Model
import Arche.Lessons.IsingModel.Contraction
import Mathlib.Data.Sym.Sym2
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The circle theorem of Lee and Yang

The partition function is a polynomial in one variable for each point. Without couplings it is
the product of the factors `1 + z x`. The couplings are added one unordered pair after the other,
and each of them is a contraction in the two variables of the pair.
-/

noncomputable section
namespace Arche.Lessons.IsingModel.LeeYang

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The coefficient of the set `S`: the product of `exp (-2 K x y)` for `x ∈ S`, `y ∉ S`. -/
def coef (K : V → V → ℝ) (S : Finset V) : ℝ := ∏ x ∈ S, ∏ y ∈ Sᶜ, Real.exp (-2 * K x y)

/-- The polynomial `P` of Lee and Yang in the variables `z x`. -/
def P (K : V → V → ℝ) (z : V → ℂ) : ℂ := ∑ S : Finset V, (coef K S : ℂ) * ∏ x ∈ S, z x

/-- The polynomial `p` in one variable. -/
def p (K : V → V → ℝ) : Polynomial ℂ :=
  ∑ S : Finset V, Polynomial.C (coef K S : ℂ) * Polynomial.X ^ S.card

/-- The polynomial `p` arises from `P` if all variables are equal. -/
lemma eval_p (K : V → V → ℝ) (z : ℂ) : (p K).eval z = P K fun _ => z := by
  simp [p, P, Polynomial.eval_finsetSum]

/-- The partition function with the couplings `K` and one complex field `h`. Each pair counts
once, since the sum over ordered pairs is halved. -/
def Z (K : V → V → ℝ) (h : ℂ) : ℂ :=
  ∑ σ : V → Bool, Complex.exp
    (((∑ x, ∑ y ∈ univ.erase x, K x y * sp (σ x) * sp (σ y)) / 2 : ℝ) +
      h * ∑ x, (sp (σ x) : ℂ))

/-- For real `h` this is the partition function of the Ising model. -/
lemma Z_ofReal (K : V → V → ℝ) (h : ℝ) : Z K h = (part (ising K fun _ => h) : ℂ) := by
  rw [Z, part, Complex.ofReal_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [weight_ising, Complex.ofReal_exp, ← mul_sum]
  push_cast
  rfl

/-! ### Step 1: one coupling at a time -/

/-- `S` contains exactly one of the two points of the pair. -/
def Sep (S : Finset V) (e : Sym2 V) : Prop := ∃ x ∈ S, ∃ y ∈ Sᶜ, e = s(x, y)

lemma sep_mk (S : Finset V) (x y : V) :
    Sep S s(x, y) ↔ (x ∈ S ∧ y ∉ S) ∨ (x ∉ S ∧ y ∈ S) := by
  constructor
  · rintro ⟨u, hu, v, hv, e⟩
    rw [mem_compl] at hv
    rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨hu, hv⟩
    · exact .inr ⟨hv, hu⟩
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
    · exact ⟨x, h, y, mem_compl.2 h', rfl⟩
    · exact ⟨y, h', x, mem_compl.2 h, Sym2.eq_swap⟩

open Classical in
/-- The coefficient of `S` if only the couplings of the pairs in `E` are present. -/
def partial_ (a : Sym2 V → ℝ) (E : Finset (Sym2 V)) (S : Finset V) : ℝ :=
  ∏ e ∈ E, if Sep S e then a e else 1

/-- The factor of an unordered pair. -/
def fac (K : V → V → ℝ) (sym : ∀ x y, K x y = K y x) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun x y => Real.exp (-2 * K x y), fun x y => by simp only [sym x y]⟩

/-- With all pairs present one gets the coefficient of `P`. -/
lemma partial_univ (K : V → V → ℝ) (sym : ∀ x y, K x y = K y x) (S : Finset V) :
    partial_ (fac K sym) univ S = coef K S := by
  classical
  have himage : (univ.filter (Sep S)) = (S ×ˢ Sᶜ).image fun q => s(q.1, q.2) := by
    ext e
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_product, Prod.exists, Sep]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩; exact ⟨x, y, ⟨hx, hy⟩, rfl⟩
    · rintro ⟨x, y, ⟨hx, hy⟩, rfl⟩; exact ⟨x, hx, y, hy, rfl⟩
  rw [partial_, ← prod_filter, himage, prod_image, prod_product, coef]
  · rfl
  · rintro ⟨x, y⟩ h ⟨u, v⟩ h' e
    simp only [coe_product, Set.mem_prod, mem_coe, mem_compl] at h h'
    rcases Sym2.eq_iff.1 e with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exact absurd (show v ∈ S from (show x = v from h1) ▸ h.1) h'.2

/-- The factors of the monomial of `S` that belong to `x` and `y` are split off. -/
lemma split_prod (S : Finset V) {x y : V} (ne : x ≠ y) (z : V → ℂ) :
    ∏ w ∈ S, z w = (∏ w ∈ (univ.erase x).erase y, if w ∈ S then z w else 1) *
      (if x ∈ S then z x else 1) * (if y ∈ S then z y else 1) := by
  have h : ∏ w ∈ S, z w = ∏ w, if w ∈ S then z w else 1 := by simp
  rw [h, ← mul_prod_erase univ _ (mem_univ x),
    ← mul_prod_erase (univ.erase x) _ (mem_erase.2 ⟨ne.symm, mem_univ y⟩)]
  ring

/-- One more coupling: if the polynomial with coefficients `c` has no zeros in the discs, then
this stays true if the terms of the sets with exactly one of `x`, `y` get a factor `a` with
`0 < a ≤ 1`. -/
lemma add_coupling (c c' : Finset V → ℝ) {x y : V} (ne : x ≠ y) {a : ℝ} (ha : 0 < a)
    (ha' : a ≤ 1) (same : ∀ S, ¬ Sep S s(x, y) → c' S = c S)
    (damp : ∀ S, Sep S s(x, y) → c' S = a * c S)
    (h : ∀ z : V → ℂ, (∀ w, ‖z w‖ < 1) → ∑ S : Finset V, (c S : ℂ) * ∏ w ∈ S, z w ≠ 0)
    (z : V → ℂ) (hz : ∀ w, ‖z w‖ < 1) : ∑ S : Finset V, (c' S : ℂ) * ∏ w ∈ S, z w ≠ 0 := by
  -- the other variables are fixed
  let g : Finset V → ℂ := fun S =>
    (c S : ℂ) * ∏ w ∈ (univ.erase x).erase y, if w ∈ S then z w else 1
  let A := ∑ S : Finset V, if x ∉ S ∧ y ∉ S then g S else 0
  let B := ∑ S : Finset V, if x ∈ S ∧ y ∉ S then g S else 0
  let C := ∑ S : Finset V, if x ∉ S ∧ y ∈ S then g S else 0
  let D := ∑ S : Finset V, if x ∈ S ∧ y ∈ S then g S else 0
  -- the old polynomial in the two variables of the pair
  have old : ∀ u v : ℂ, ‖u‖ < 1 → ‖v‖ < 1 → A + B * u + C * v + D * u * v ≠ 0 := by
    intro u v hu hv
    let z' : V → ℂ := fun w => if w = x then u else if w = y then v else z w
    have hz' : ∀ w, ‖z' w‖ < 1 := by
      intro w; simp only [z']; split_ifs; exacts [hu, hv, hz w]
    have hx : z' x = u := by simp [z']
    have hy : z' y = v := by simp [z', ne.symm]
    convert h z' hz' using 1
    simp only [A, B, C, D, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun S _ => ?_
    have hg : g S = (c S : ℂ) * ∏ w ∈ (univ.erase x).erase y, if w ∈ S then z' w else 1 := by
      simp only [g]
      congr 1
      refine prod_congr rfl fun w hw => ?_
      have h1 : w ≠ y := ne_of_mem_erase hw
      have h2 : w ≠ x := ne_of_mem_erase (mem_of_mem_erase hw)
      simp [z', h1, h2]
    rw [split_prod S ne z', hx, hy, ← mul_assoc, ← mul_assoc, ← hg]
    by_cases h1 : x ∈ S <;> by_cases h2 : y ∈ S <;> simp [h1, h2]
  -- the new polynomial has the mixed coefficients `a B` and `a C`
  have new : ∑ S : Finset V, (c' S : ℂ) * ∏ w ∈ S, z w =
      A + a * B * z x + a * C * z y + D * z x * z y := by
    simp only [A, B, C, D, mul_sum, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun S _ => ?_
    rw [split_prod S ne z]
    by_cases h1 : x ∈ S <;> by_cases h2 : y ∈ S
    · rw [same S (by simp [sep_mk, h1, h2])]; simp [h1, h2, g]; ring
    · rw [damp S (by simp [sep_mk, h1, h2])]; simp [h1, h2, g]; ring
    · rw [damp S (by simp [sep_mk, h1, h2])]; simp [h1, h2, g]; ring
    · rw [same S (by simp [sep_mk, h1, h2])]; simp [h1, h2, g]
  rw [new]
  exact (Contraction.contraction A B C D old).2 a (by linarith) ha' _ _ (hz x) (hz y)

/-- Step 1: `P` has no zeros in the product of the open unit discs. -/
theorem no_zeros (K : V → V → ℝ) (sym : ∀ x y, K x y = K y x) (pos : ∀ x y, x ≠ y → 0 ≤ K x y)
    (z : V → ℂ) (hz : ∀ x, ‖z x‖ < 1) : P K z ≠ 0 := by
  classical
  have main : ∀ E : Finset (Sym2 V), ∀ z : V → ℂ, (∀ x, ‖z x‖ < 1) →
      ∑ S : Finset V, (partial_ (fac K sym) E S : ℂ) * ∏ x ∈ S, z x ≠ 0 := by
    intro E
    induction E using Finset.induction_on with
    | empty =>
      -- without couplings the polynomial is a product
      intro z hz
      have : ∑ S : Finset V, (partial_ (fac K sym) ∅ S : ℂ) * ∏ x ∈ S, z x =
          ∏ x, (1 + z x) := by
        rw [prod_one_add]; simp [partial_]
      rw [this, prod_ne_zero_iff]
      intro x _ h0
      have h1 := hz x
      rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one] at h1
      exact lt_irrefl _ h1
    | insert e E he ih =>
      induction e using Sym2.ind with
      | _ x y =>
      have step : ∀ S, partial_ (fac K sym) (insert s(x, y) E) S =
          (if Sep S s(x, y) then Real.exp (-2 * K x y) else 1) * partial_ (fac K sym) E S :=
        fun S => by rw [partial_, prod_insert he]; rfl
      by_cases ne : x = y
      · -- a pair of equal points is never separated
        intro z hz
        have same : ∀ S, partial_ (fac K sym) (insert s(x, y) E) S = partial_ (fac K sym) E S :=
          fun S => by rw [step, ite_eq_right (by rw [sep_mk, ne]; tauto), one_mul]
        simpa only [same] using ih z hz
      · exact add_coupling _ _ ne (Real.exp_pos (-2 * K x y))
          (Real.exp_le_one_iff.2 (by linarith [pos x y ne]))
          (fun S hS => by rw [step, ite_eq_right hS, one_mul])
          (fun S hS => by rw [step, ite_eq_left hS]) ih
  simpa only [partial_univ, P] using main univ z hz

/-! ### Step 2: the zeros of `p` -/

/-- A set and its complement have the same coefficient. -/
lemma coef_compl (K : V → V → ℝ) (sym : ∀ x y, K x y = K y x) (S : Finset V) :
    coef K Sᶜ = coef K S := by
  rw [coef, coef, compl_compl, prod_comm]
  exact prod_congr rfl fun x _ => prod_congr rfl fun y _ => by rw [sym]

lemma reciprocal (K : V → V → ℝ) (sym : ∀ x y, K x y = K y x) {z : ℂ} (hz : z ≠ 0) :
    (p K).eval z = z ^ Fintype.card V * (p K).eval (1 / z) := by
  simp only [eval_p, P, prod_const, mul_sum]
  rw [← Equiv.sum_comp (Function.Involutive.toPerm (compl : Finset V → Finset V) compl_involutive)]
  refine sum_congr rfl fun S _ => ?_
  rw [Function.Involutive.coe_toPerm, coef_compl K sym, card_compl,
    pow_sub₀ z hz (card_le_univ S), one_div, inv_pow]
  ring

/-- Step 2: all zeros of `p` lie on the unit circle. -/
theorem zeros [Nonempty V] (K : V → V → ℝ) (sym : ∀ x y, K x y = K y x)
    (pos : ∀ x y, x ≠ y → 0 ≤ K x y) {z : ℂ} (hz : (p K).eval z = 0) : ‖z‖ = 1 := by
  have outside : ∀ w : ℂ, (p K).eval w = 0 → 1 ≤ ‖w‖ := by
    intro w hw
    by_contra hlt
    exact no_zeros K sym pos (fun _ => w) (fun _ => not_le.1 hlt) (by rw [← eval_p, hw])
  have h1 := outside z hz
  have hz0 : z ≠ 0 := by rintro rfl; norm_num at h1
  have hinv : (p K).eval (1 / z) = 0 := by
    have := reciprocal K sym hz0
    rw [hz] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ hz0)
  have h2 := outside _ hinv
  rw [norm_div, norm_one, le_div_iff₀ (by linarith), one_mul] at h2
  exact le_antisymm h2 h1

/-! ### Step 3: the partition function -/

/-- The configuration with the set `S` of minus spins. -/
def minusOn : Finset V ≃ (V → Bool) where
  toFun S x := decide (x ∉ S)
  invFun σ := univ.filter fun x => σ x = false
  left_inv S := by ext; simp
  right_inv σ := by ext; simp

lemma sp_minusOn (S : Finset V) (x : V) : sp (minusOn S x) = if x ∈ S then -1 else 1 := by
  by_cases h : x ∈ S <;> simp [minusOn, h]

/-- The energy of the couplings, by the set of minus spins. -/
lemma energy (K : V → V → ℝ) (sym : ∀ x y, K x y = K y x) (S : Finset V) :
    (∑ x, ∑ y ∈ univ.erase x, K x y * sp (minusOn S x) * sp (minusOn S y)) / 2 =
      (∑ x, ∑ y ∈ univ.erase x, K x y) / 2 + ∑ x ∈ S, ∑ y ∈ Sᶜ, -2 * K x y := by
  have pair : ∀ x y, K x y - K x y * sp (minusOn S x) * sp (minusOn S y) =
      (if x ∈ S then if y ∈ Sᶜ then 2 * K x y else 0 else 0) +
      (if y ∈ S then if x ∈ Sᶜ then 2 * K y x else 0 else 0) := by
    intro x y
    rw [sp_minusOn, sp_minusOn, sym y x]
    by_cases h1 : x ∈ S <;> by_cases h2 : y ∈ S <;> simp [h1, h2] <;> ring
  have diff : ∑ x, ∑ y ∈ univ.erase x, K x y -
      ∑ x, ∑ y ∈ univ.erase x, K x y * sp (minusOn S x) * sp (minusOn S y) =
      2 * ∑ x ∈ S, ∑ y ∈ Sᶜ, 2 * K x y := by
    calc _ = ∑ x, ∑ y, (K x y - K x y * sp (minusOn S x) * sp (minusOn S y)) := by
          rw [← sum_sub_distrib]
          refine sum_congr rfl fun x _ => ?_
          rw [← sum_sub_distrib]
          refine sum_subset (erase_subset _ _) fun y _ hy => ?_
          have : y = x := by simpa using hy
          rw [this, mul_assoc, sp_mul_self]; ring
      _ = ∑ x ∈ S, ∑ y ∈ Sᶜ, 2 * K x y + ∑ x ∈ S, ∑ y ∈ Sᶜ, 2 * K x y := by
          have one : ∑ x, ∑ y, (if x ∈ S then if y ∈ Sᶜ then 2 * K x y else 0 else 0) =
              ∑ x ∈ S, ∑ y ∈ Sᶜ, 2 * K x y := by
            rw [← sum_filter_add_sum_filter_not univ (· ∈ S)]
            rw [filter_mem_eq_inter, univ_inter, add_eq_left.2]
            · refine sum_congr rfl fun x hx => ?_
              simp only [hx, ite_true]
              rw [← sum_filter, filter_mem_eq_inter, univ_inter]
            · exact sum_eq_zero fun x hx => by simp [(mem_filter.1 hx).2]
          simp only [pair, sum_add_distrib]
          rw [one]
          congr 1
          rw [sum_comm, one]
      _ = _ := by ring
  have neg : ∑ x ∈ S, ∑ y ∈ Sᶜ, -2 * K x y = -∑ x ∈ S, ∑ y ∈ Sᶜ, 2 * K x y := by
    simp only [← sum_neg_distrib, neg_mul]
  rw [neg]
  linarith

/-- The sum of the spins, by the set of minus spins. -/
lemma total (S : Finset V) :
    ∑ x, (sp (minusOn S x) : ℂ) = Fintype.card V - 2 * S.card := by
  have : ∀ x, (sp (minusOn S x) : ℂ) = 1 - 2 * (if x ∈ S then 1 else 0) := by
    intro x; rw [sp_minusOn]; split_ifs <;> norm_num
  simp [this, sum_sub_distrib, mul_comm]

/-- Step 3, the formula. -/
theorem partition (K : V → V → ℝ) (sym : ∀ x y, K x y = K y x) (h : ℂ) :
    Z K h = Complex.exp (((∑ x, ∑ y ∈ univ.erase x, K x y) / 2 : ℝ) + h * Fintype.card V) *
      (p K).eval (Complex.exp (-2 * h)) := by
  rw [Z, ← Equiv.sum_comp minusOn, eval_p, P, mul_sum]
  refine sum_congr rfl fun S _ => ?_
  have hc : (coef K S : ℂ) = Complex.exp ((∑ x ∈ S, ∑ y ∈ Sᶜ, -2 * K x y : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_sum, coef]
    simp only [Real.exp_sum]
  rw [energy K sym, total, prod_const, hc, ← Complex.exp_natCast_mul, ← Complex.exp_add,
    ← Complex.exp_add, Complex.ofReal_add]
  congr 1
  ring

/-- The circle theorem, certifying `prob.ising.lee-yang.proof`. -/
theorem lee_yang [Nonempty V] (K : V → V → ℝ) (sym : ∀ x y, K x y = K y x)
    (pos : ∀ x y, x ≠ y → 0 ≤ K x y) :
    (∀ z : V → ℂ, (∀ x, ‖z x‖ < 1) → P K z ≠ 0) ∧
    (∀ z : ℂ, (p K).eval z = 0 → ‖z‖ = 1) ∧
    (∀ h : ℂ, Z K h =
      Complex.exp (((∑ x, ∑ y ∈ univ.erase x, K x y) / 2 : ℝ) + h * Fintype.card V) *
        (p K).eval (Complex.exp (-2 * h))) ∧
    (∀ h : ℂ, Z K h = 0 → h.re = 0) := by
  refine ⟨no_zeros K sym pos, fun z => zeros K sym pos, partition K sym, fun h h0 => ?_⟩
  rw [partition K sym] at h0
  have h1 := zeros K sym pos ((mul_eq_zero.1 h0).resolve_left (Complex.exp_ne_zero _))
  rw [Complex.norm_exp, Real.exp_eq_one_iff] at h1
  simpa using h1

end Arche.Lessons.IsingModel.LeeYang
