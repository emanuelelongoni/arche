import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
Common definitions for functions on the cube `{-1,1}^ι`, for a finite type `ι` of places.
For `ι = Fin n` they are the definitions of the atoms `comb.boolean.characters`,
`comb.boolean.influences` and `comb.boolean.noise`.
-/
namespace Arche.Lessons.YesNoFunctions.Shared
open Finset

/-- The cube: one sign for every place. It is a group under multiplication of coordinates. -/
abbrev Cube (ι : Type*) := ι → ℤˣ

/-- A sign as a real number. -/
def sgn (u : ℤˣ) : ℝ := ((u : ℤ) : ℝ)

@[simp] lemma sgn_one : sgn 1 = 1 := by simp [sgn]
@[simp] lemma sgn_neg (u : ℤˣ) : sgn (-u) = -sgn u := by simp [sgn]
@[simp] lemma sgn_mul (u v : ℤˣ) : sgn (u * v) = sgn u * sgn v := by simp [sgn]
lemma sgn_eq (u : ℤˣ) : sgn u = 1 ∨ sgn u = -1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp
@[simp] lemma sgn_sq (u : ℤˣ) : sgn u ^ 2 = 1 := by
  rcases sgn_eq u with h | h <;> simp [h]
@[simp] lemma sgn_mul_self (u : ℤˣ) : sgn u * sgn u = 1 := by
  rw [← pow_two, sgn_sq]
lemma sgn_injective : Function.Injective sgn := fun u v h => by
  apply Units.ext
  exact_mod_cast (show ((u : ℤ) : ℝ) = ((v : ℤ) : ℝ) from h)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The mean `E(f)` of the `2^n` values of `f`. -/
noncomputable def mean (f : Cube ι → ℝ) : ℝ := (∑ x, f x) / 2 ^ Fintype.card ι

/-- The probability of `p` for a uniformly chosen point: the number of points with `p`,
divided by `2^n`. -/
noncomputable def prob (p : Cube ι → Prop) [DecidablePred p] : ℝ :=
  (#{x | p x} : ℝ) / 2 ^ Fintype.card ι

/-- `Var(f) = E(f²) - E(f)²`. -/
noncomputable def var (f : Cube ι → ℝ) : ℝ := mean (fun x => f x ^ 2) - mean f ^ 2

/-- The function `χ_S`, the product of the signs at the places in `S`. -/
def chi {ι : Type*} (S : Finset ι) (x : Cube ι) : ℝ := ∏ i ∈ S, sgn (x i)

/-- The Walsh coefficient `E(f χ_S)`. -/
noncomputable def coeff (f : Cube ι → ℝ) (S : Finset ι) : ℝ := mean (fun x => f x * chi S x)

open Classical in
/-- The degree: the largest `|S|` with a coefficient different from zero (and `0` for `f = 0`). -/
noncomputable def degree (f : Cube ι → ℝ) : ℕ :=
  ({S | coeff f S ≠ 0} : Finset (Finset ι)).sup Finset.card

/-- A yes-no function has values in `{-1,1}`. -/
def YesNo {ι : Type*} (f : Cube ι → ℝ) : Prop := ∀ x, f x = 1 ∨ f x = -1

/-- The point `x^{(i)}` that differs from `x` exactly at the place `i`. -/
def flip {ι : Type*} [DecidableEq ι] (i : ι) (x : Cube ι) : Cube ι := Function.update x i (-x i)

/-- `D_i f(x) = (f(x) - f(x^{(i)})) / 2`. -/
noncomputable def diff {ι : Type*} [DecidableEq ι] (i : ι) (f : Cube ι → ℝ) (x : Cube ι) : ℝ :=
  (f x - f (flip i x)) / 2

/-- The influence `Inf_i(f) = E((D_i f)²)`. -/
noncomputable def inf (i : ι) (f : Cube ι → ℝ) : ℝ := mean (fun x => diff i f x ^ 2)

/-- The total influence `I(f)`. -/
noncomputable def totalInf (f : Cube ι → ℝ) : ℝ := ∑ i, inf i f

/-- `f` depends on the coordinate `i` if `D_i f ≠ 0`. -/
def DependsOn {ι : Type*} [DecidableEq ι] (f : Cube ι → ℝ) (i : ι) : Prop := diff i f ≠ 0

/-- The probability of the point `w` when its coordinates are independent and each is `1` with
probability `(1+ρ)/2` and `-1` with probability `(1-ρ)/2`. -/
noncomputable def weight {ι : Type*} [Fintype ι] (ρ : ℝ) (w : Cube ι) : ℝ :=
  ∏ i, if w i = 1 then (1 + ρ) / 2 else (1 - ρ) / 2

/-- The noise operator `T_ρ f(x) = E_w(f(xw))`. -/
noncomputable def noise (ρ : ℝ) (f : Cube ι → ℝ) (x : Cube ι) : ℝ :=
  ∑ w, weight ρ w * f (x * w)

/-- The stability `E(f(x) f(xw))` for `x` uniform and independent of `w`. -/
noncomputable def stab (ρ : ℝ) (f : Cube ι → ℝ) : ℝ :=
  ∑ p : Cube ι × Cube ι, (1 / 2 ^ Fintype.card ι * weight ρ p.2) * (f p.1 * f (p.1 * p.2))

/-! ### Elementary rules -/

lemma card_cube : Fintype.card (Cube ι) = 2 ^ Fintype.card ι := by simp

lemma mean_add (f g : Cube ι → ℝ) : mean (fun x => f x + g x) = mean f + mean g := by
  simp only [mean, sum_add_distrib, add_div]

lemma mean_sub (f g : Cube ι → ℝ) : mean (fun x => f x - g x) = mean f - mean g := by
  simp only [mean, sum_sub_distrib, sub_div]

lemma mean_neg (f : Cube ι → ℝ) : mean (fun x => -f x) = -mean f := by
  simp only [mean, sum_neg_distrib, neg_div]

lemma mean_const_mul (c : ℝ) (f : Cube ι → ℝ) : mean (fun x => c * f x) = c * mean f := by
  simp only [mean, ← mul_sum, mul_div_assoc]

lemma mean_mul_const (c : ℝ) (f : Cube ι → ℝ) : mean (fun x => f x * c) = mean f * c := by
  simp only [mul_comm _ c, mean_const_mul]

lemma mean_sum {κ : Type*} (s : Finset κ) (f : κ → Cube ι → ℝ) :
    mean (fun x => ∑ k ∈ s, f k x) = ∑ k ∈ s, mean (f k) := by
  simp only [mean, sum_div]
  exact sum_comm

@[simp] lemma mean_const (c : ℝ) : mean (fun _ : Cube ι => c) = c := by
  simp [mean]

lemma mean_mono {f g : Cube ι → ℝ} (h : ∀ x, f x ≤ g x) : mean f ≤ mean g := by
  unfold mean
  gcongr with x
  exact h x

lemma mean_nonneg {f : Cube ι → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ mean f :=
  div_nonneg (sum_nonneg fun x _ => h x) (by positivity)

/-- A nonnegative function with mean zero is zero. -/
lemma eq_zero_of_mean {f : Cube ι → ℝ} (h : ∀ x, 0 ≤ f x) (h0 : mean f = 0) (x : Cube ι) :
    f x = 0 := by
  have h1 : ∑ x, f x = 0 := by
    rcases div_eq_zero_iff.1 h0 with h | h
    · exact h
    · exact absurd h (by positivity)
  exact (sum_eq_zero_iff_of_nonneg fun x _ => h x).1 h1 x (mem_univ x)

/-- The mean does not change when the points are permuted. -/
lemma mean_equiv (e : Cube ι ≃ Cube ι) (f : Cube ι → ℝ) : mean (fun x => f (e x)) = mean f := by
  unfold mean
  rw [e.sum_comp f]

lemma prob_eq_mean (p : Cube ι → Prop) [DecidablePred p] :
    prob p = mean (fun x => if p x then 1 else 0) := by
  simp [prob, mean]

omit [Fintype ι] in
@[simp] lemma flip_self (i : ι) (x : Cube ι) : flip i x i = -x i := by simp [flip]

omit [Fintype ι] in
lemma flip_ne {i j : ι} (h : j ≠ i) (x : Cube ι) : flip i x j = x j := by simp [flip, h]

omit [Fintype ι] in
@[simp] lemma flip_flip (i : ι) (x : Cube ι) : flip i (flip i x) = x := by
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [flip_ne h]

omit [Fintype ι] in
lemma flip_ne_self (i : ι) (x : Cube ι) : flip i x ≠ x := fun h => by
  have := congrFun h i
  rw [flip_self] at this
  generalize x i = u at this
  revert u; decide

/-- Changing one sign is a permutation of the cube. -/
def flipEquiv {ι : Type*} [DecidableEq ι] (i : ι) : Cube ι ≃ Cube ι :=
  ⟨flip i, flip i, flip_flip i, flip_flip i⟩

lemma mean_flip (i : ι) (f : Cube ι → ℝ) : mean (fun x => f (flip i x)) = mean f :=
  mean_equiv (flipEquiv i) f

omit [Fintype ι] [DecidableEq ι] in
@[simp] lemma chi_empty (x : Cube ι) : chi ∅ x = 1 := by simp [chi]

omit [Fintype ι] [DecidableEq ι] in
lemma chi_mul (S : Finset ι) (x y : Cube ι) : chi S (x * y) = chi S x * chi S y := by
  simp [chi, prod_mul_distrib]

lemma coeff_empty (f : Cube ι → ℝ) : coeff f ∅ = mean f := by simp [coeff]

omit [Fintype ι] [DecidableEq ι] in
lemma YesNo.sq {f : Cube ι → ℝ} (h : YesNo f) (x : Cube ι) : f x ^ 2 = 1 := by
  rcases h x with h | h <;> simp [h]

lemma YesNo.mean_sq {f : Cube ι → ℝ} (h : YesNo f) : mean (fun x => f x ^ 2) = 1 := by
  simp [h.sq]

lemma inf_nonneg (i : ι) (f : Cube ι → ℝ) : 0 ≤ inf i f := mean_nonneg fun _ => sq_nonneg _

end Arche.Lessons.YesNoFunctions.Shared
