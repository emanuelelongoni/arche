import Arche.Lessons.YesNoFunctions.Expansion

/-! The noise operator, by applying the random errors to one character. -/
namespace Arche.Lessons.YesNoFunctions.Noise
open Finset hiding inf
open Shared Expansion

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The random point `w` -/

lemma sum_units (F : ℤˣ → ℝ) : ∑ u, F u = F 1 + F (-1) := by
  rw [UnitsInt.univ]
  exact sum_pair (by decide)

omit [DecidableEq ι] in
lemma weight_nonneg {ρ : ℝ} (h1 : -1 ≤ ρ) (h2 : ρ ≤ 1) (w : Cube ι) : 0 ≤ weight ρ w :=
  prod_nonneg fun i _ => by split_ifs <;> linarith

/-- The coordinates of `w` are independent: the mean of a product of functions of the single
coordinates is the product of their means. -/
lemma independent (ρ : ℝ) (F : ι → ℤˣ → ℝ) :
    ∑ w : Cube ι, weight ρ w * ∏ i, F i (w i)
      = ∏ i, ((1 + ρ) / 2 * F i 1 + (1 - ρ) / 2 * F i (-1)) := by
  have h : ∀ i, (1 + ρ) / 2 * F i 1 + (1 - ρ) / 2 * F i (-1)
      = ∑ u : ℤˣ, (if u = 1 then (1 + ρ) / 2 else (1 - ρ) / 2) * F i u := fun i => by
    rw [sum_units, ite_eq_left rfl, ite_eq_right (by decide)]
  simp only [h, Fintype.prod_sum, weight, prod_mul_distrib]

lemma sum_weight (ρ : ℝ) : ∑ w : Cube ι, weight ρ w = 1 := by
  have h := independent (ι := ι) ρ (fun _ _ => 1)
  simp only [prod_const_one, mul_one] at h
  rw [h]
  exact prod_eq_one fun _ _ => by ring

/-- `E(χ_S(w)) = ρ^|S|`, since `E(w_i) = ρ`. -/
lemma mean_chi_weight (ρ : ℝ) (S : Finset ι) :
    ∑ w : Cube ι, weight ρ w * chi S w = ρ ^ #S := by
  have h : ∀ w : Cube ι, chi S w = ∏ i, (if i ∈ S then sgn (w i) else 1) := fun w => by
    simp [chi]
  simp only [h]
  rw [independent ρ (fun i u => if i ∈ S then sgn u else 1)]
  have h1 : ∀ i, (1 + ρ) / 2 * (if i ∈ S then sgn 1 else 1)
      + (1 - ρ) / 2 * (if i ∈ S then sgn (-1) else 1) = if i ∈ S then ρ else 1 := fun i => by
    split_ifs
    · rw [sgn_neg, sgn_one]; ring
    · ring
  simp only [h1]
  simp

/-! ### Step 1: the coefficients -/

/-- `T_ρ χ_S = ρ^|S| χ_S`. -/
lemma noise_chi (ρ : ℝ) (S : Finset ι) (x : Cube ι) :
    noise ρ (chi S) x = ρ ^ #S * chi S x := by
  unfold noise
  rw [← mean_chi_weight, sum_mul]
  exact sum_congr rfl fun w _ => by rw [chi_mul]; ring

/-- `T_ρ` is linear, so it acts on every sum of the functions `χ_S`. -/
lemma noise_of_expansion (ρ : ℝ) {f : Cube ι → ℝ} {c : Finset ι → ℝ}
    (hf : ∀ x, f x = ∑ S, c S * chi S x) (x : Cube ι) :
    noise ρ f x = ∑ S, ρ ^ #S * c S * chi S x := by
  have h : noise ρ f x = ∑ S, c S * noise ρ (chi S) x := by
    unfold noise
    simp only [hf, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun S _ => sum_congr rfl fun w _ => by ring
  rw [h]
  exact sum_congr rfl fun S _ => by rw [noise_chi]; ring

lemma noise_expansion (ρ : ℝ) (f : Cube ι → ℝ) (x : Cube ι) :
    noise ρ f x = ∑ S, ρ ^ #S * coeff f S * chi S x :=
  noise_of_expansion ρ (expansion f) x

lemma coeff_noise (ρ : ℝ) (f : Cube ι → ℝ) (S : Finset ι) :
    coeff (noise ρ f) S = ρ ^ #S * coeff f S :=
  (coeff_unique (noise_expansion ρ f) S).symm

/-! ### Step 2: composition and symmetry -/

lemma noise_noise (ρ σ : ℝ) (f : Cube ι → ℝ) : noise ρ (noise σ f) = noise (ρ * σ) f :=
  ext_coeff fun S => by simp only [coeff_noise, mul_pow]; ring

lemma mean_mul_noise (ρ : ℝ) (f g : Cube ι → ℝ) :
    mean (fun x => f x * noise ρ g x) = ∑ S, ρ ^ #S * coeff f S * coeff g S := by
  rw [mean_mul]
  exact sum_congr rfl fun S _ => by rw [coeff_noise]; ring

lemma noise_symm (ρ : ℝ) (f g : Cube ι → ℝ) :
    mean (fun x => f x * noise ρ g x) = mean (fun x => noise ρ f x * g x) := by
  rw [mean_mul_noise, mean_mul]
  exact sum_congr rfl fun S _ => by rw [coeff_noise]

/-! ### Step 3: stability -/

/-- The mean over `w` is taken first, for fixed `x`. -/
lemma stab_eq (ρ : ℝ) (f : Cube ι → ℝ) : stab ρ f = mean (fun x => f x * noise ρ f x) := by
  unfold stab mean noise
  rw [Fintype.sum_prod_type, sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum, sum_div]
  exact sum_congr rfl fun w _ => by ring

/-- The probability of a set of pairs `(x,w)`, for `x` uniform and independent of `w`. -/
noncomputable def pairProb (ρ : ℝ) (p : Cube ι × Cube ι → Prop) [DecidablePred p] : ℝ :=
  ∑ q with p q, 1 / 2 ^ Fintype.card ι * weight ρ q.2

lemma pair_total (ρ : ℝ) :
    ∑ q : Cube ι × Cube ι, 1 / 2 ^ Fintype.card ι * weight ρ q.2 = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [← mul_sum, sum_weight]
  simp

open Classical in
/-- `f(x) f(xw)` is `1` if the two values agree, and `-1` otherwise. -/
lemma prob_ne (ρ : ℝ) {f : Cube ι → ℝ} (hf : YesNo f) :
    pairProb ρ (fun q => f q.1 ≠ f (q.1 * q.2)) = 1 / 2 * (1 - stab ρ f) := by
  have h : ∀ q : Cube ι × Cube ι, f q.1 * f (q.1 * q.2)
      = 1 - 2 * (if f q.1 ≠ f (q.1 * q.2) then 1 else 0) := fun q => by
    rcases hf q.1 with h1 | h1 <;> rcases hf (q.1 * q.2) with h2 | h2 <;>
      rw [h1, h2] <;> norm_num
  have h1 : stab ρ f = 1 - 2 * pairProb ρ (fun q => f q.1 ≠ f (q.1 * q.2)) := by
    unfold stab pairProb
    refine Eq.trans ?_ (congrArg (· - _) (pair_total (ι := ι) ρ))
    rw [sum_filter, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun q _ => ?_
    rw [h]
    split_ifs <;> ring
  rw [h1]
  ring

open Classical in
/-- Certifies `comb.boolean.noise.proof`: parts (a), (b) and (c). The first clause says that `w`
is a random point: its weights are nonnegative with sum `1`. -/
theorem noiseOperator {ρ : ℝ} (h1 : -1 ≤ ρ) (h2 : ρ ≤ 1) :
    ((∀ w : Cube ι, 0 ≤ weight ρ w) ∧ ∑ w : Cube ι, weight ρ w = 1) ∧
    (∀ f : Cube ι → ℝ, noise ρ f = fun x => ∑ S, ρ ^ #S * coeff f S * chi S x) ∧
    (∀ σ : ℝ, -1 ≤ σ → σ ≤ 1 → ∀ f : Cube ι → ℝ, noise ρ (noise σ f) = noise (ρ * σ) f) ∧
    (∀ f g : Cube ι → ℝ,
      mean (fun x => f x * noise ρ g x) = mean (fun x => noise ρ f x * g x)) ∧
    (∀ f : Cube ι → ℝ, stab ρ f = mean (fun x => f x * noise ρ f x) ∧
      stab ρ f = ∑ S, ρ ^ #S * coeff f S ^ 2) ∧
    (∀ f : Cube ι → ℝ, YesNo f →
      pairProb ρ (fun q => f q.1 ≠ f (q.1 * q.2)) = 1 / 2 * (1 - stab ρ f)) := by
  refine ⟨⟨weight_nonneg h1 h2, sum_weight ρ⟩, fun f => funext (noise_expansion ρ f),
    fun σ _ _ f => noise_noise ρ σ f, noise_symm ρ, fun f => ⟨stab_eq ρ f, ?_⟩,
    fun f hf => prob_ne ρ hf⟩
  rw [stab_eq, mean_mul_noise]
  exact sum_congr rfl fun S _ => by ring

end Arche.Lessons.YesNoFunctions.Noise
