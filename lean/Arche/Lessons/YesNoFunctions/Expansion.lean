import Arche.Lessons.YesNoFunctions.Shared

/-! The Walsh expansion, by multiplying out the indicator of a point. -/
namespace Arche.Lessons.YesNoFunctions.Expansion
open Finset Shared

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Step 1: mean values -/

omit [Fintype ι] in
/-- `χ_S χ_T = χ_U`, where `U` contains the elements of exactly one of `S` and `T`. -/
lemma chi_mul_chi (S T : Finset ι) (x : Cube ι) :
    chi S x * chi T x = chi (symmDiff S T) x := by
  have hS : chi S x = chi (S \ T) x * chi (S ∩ T) x := by
    unfold chi
    rw [mul_comm]
    exact (prod_inter_mul_prod_sdiff S T _).symm
  have hT : chi T x = chi (T \ S) x * chi (S ∩ T) x := by
    unfold chi
    rw [mul_comm, inter_comm]
    exact (prod_inter_mul_prod_sdiff T S _).symm
  have hq : chi (S ∩ T) x * chi (S ∩ T) x = 1 := by
    simp [chi, ← prod_mul_distrib]
  have hU : chi (symmDiff S T) x = chi (S \ T) x * chi (T \ S) x := by
    unfold chi
    exact prod_union (disjoint_sdiff_sdiff)
  rw [hS, hT, hU]
  linear_combination (chi (S \ T) x * chi (T \ S) x) * hq

omit [Fintype ι] in
/-- `χ_U` has opposite values at `x` and `x^{(i)}` for `i ∈ U`. -/
lemma chi_flip_mem {U : Finset ι} {i : ι} (hi : i ∈ U) (x : Cube ι) :
    chi U (flip i x) = -chi U x := by
  unfold chi
  rw [← mul_prod_erase U _ hi, ← mul_prod_erase U (fun j => sgn (x j)) hi, flip_self, sgn_neg,
    neg_mul]
  congr 2
  exact prod_congr rfl fun j hj => by rw [flip_ne (ne_of_mem_erase hj)]

omit [Fintype ι] in
lemma chi_flip_notMem {U : Finset ι} {i : ι} (hi : i ∉ U) (x : Cube ι) :
    chi U (flip i x) = chi U x :=
  prod_congr rfl fun j hj => by rw [flip_ne (ne_of_mem_of_not_mem hj hi)]

/-- The mean of `χ_U` is `0` for a nonempty set `U`: the values cancel in pairs. -/
lemma mean_chi {U : Finset ι} (hU : U.Nonempty) : mean (chi U) = 0 := by
  obtain ⟨i, hi⟩ := hU
  have h := mean_flip i (chi U)
  simp only [chi_flip_mem hi] at h
  rw [mean_neg] at h
  linarith

/-- Step 1: `E(χ_S χ_T)` is `1` if `S = T`, and `0` otherwise. -/
lemma mean_chi_mul_chi (S T : Finset ι) :
    mean (fun x => chi S x * chi T x) = if S = T then 1 else 0 := by
  simp only [chi_mul_chi]
  split_ifs with h
  · subst h
    simp
  · refine mean_chi (ne_empty_iff_nonempty.1 fun h0 => h ?_)
    exact symmDiff_eq_bot.1 h0

/-! ### Step 2: existence -/

omit [DecidableEq ι] in
/-- The product `∏ (1 + a_i x_i)/2` is the indicator of the point `a`. -/
lemma prod_indicator (a x : Cube ι) :
    ∏ i, (1 + sgn (a i) * sgn (x i)) / 2 = if x = a then 1 else 0 := by
  split_ifs with h
  · subst h
    simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    refine prod_eq_zero (mem_univ i) ?_
    have : sgn (a i) * sgn (x i) = -1 := by
      rcases Int.units_eq_one_or (a i) with h1 | h1 <;>
        rcases Int.units_eq_one_or (x i) with h2 | h2 <;> simp_all
    rw [this]
    norm_num

omit [DecidableEq ι] in
/-- The same product, multiplied out. -/
lemma prod_multiplied_out (a x : Cube ι) :
    ∏ i, (1 + sgn (a i) * sgn (x i)) / 2
      = (∑ S : Finset ι, chi S a * chi S x) / 2 ^ Fintype.card ι := by
  rw [prod_div_distrib, prod_one_add]
  simp [chi, prod_mul_distrib]

/-- Step 2: every function on the cube is a sum `∑ c_S χ_S`. -/
lemma exists_expansion (f : Cube ι → ℝ) :
    ∃ c : Finset ι → ℝ, ∀ x, f x = ∑ S, c S * chi S x := by
  refine ⟨fun S => ∑ a, f a * chi S a / 2 ^ Fintype.card ι, fun x => ?_⟩
  calc f x = ∑ a, f a * (if x = a then 1 else 0) := by simp
    _ = ∑ a, f a * ((∑ S : Finset ι, chi S a * chi S x) / 2 ^ Fintype.card ι) := by
        simp only [← prod_multiplied_out, prod_indicator]
    _ = ∑ a, ∑ S, f a * chi S a / 2 ^ Fintype.card ι * chi S x := by
        refine sum_congr rfl fun a _ => ?_
        rw [sum_div, mul_sum]
        exact sum_congr rfl fun S _ => by ring
    _ = _ := by
        rw [sum_comm]
        simp only [sum_mul]

/-! ### Step 3: uniqueness and squares -/

/-- Step 3: the mean of a product of two sums. -/
lemma mean_mul_of_expansion {f g : Cube ι → ℝ} {c d : Finset ι → ℝ}
    (hf : ∀ x, f x = ∑ S, c S * chi S x) (hg : ∀ x, g x = ∑ S, d S * chi S x) :
    mean (fun x => f x * g x) = ∑ S, c S * d S := by
  have h : ∀ x, f x * g x = ∑ S, ∑ T, c S * d T * (chi S x * chi T x) := fun x => by
    rw [hf, hg, sum_mul_sum]
    exact sum_congr rfl fun S _ => sum_congr rfl fun T _ => by ring
  simp only [h]
  rw [mean_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [mean_sum]
  simp only [mean_const_mul, mean_chi_mul_chi]
  simp

/-- The case `g = χ_T`: the coefficients are determined by the function. -/
lemma coeff_unique {f : Cube ι → ℝ} {c : Finset ι → ℝ}
    (hf : ∀ x, f x = ∑ S, c S * chi S x) (T : Finset ι) : c T = coeff f T := by
  have hT : ∀ x : Cube ι, chi T x = ∑ S, (if S = T then 1 else 0) * chi S x := by simp
  have := mean_mul_of_expansion hf hT
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true] at this
  exact this.symm

lemma expansion (f : Cube ι → ℝ) (x : Cube ι) : f x = ∑ S, coeff f S * chi S x := by
  obtain ⟨c, hc⟩ := exists_expansion f
  rw [hc x]
  exact sum_congr rfl fun S _ => by rw [coeff_unique hc]

/-- Two functions with the same coefficients are equal. -/
lemma ext_coeff {f g : Cube ι → ℝ} (h : ∀ S, coeff f S = coeff g S) : f = g := by
  funext x
  rw [expansion f x, expansion g x]
  simp only [h]

lemma mean_mul (f g : Cube ι → ℝ) :
    mean (fun x => f x * g x) = ∑ S, coeff f S * coeff g S :=
  mean_mul_of_expansion (expansion f) (expansion g)

lemma mean_sq (f : Cube ι → ℝ) : mean (fun x => f x ^ 2) = ∑ S, coeff f S ^ 2 := by
  simp only [pow_two]
  exact mean_mul f f

lemma var_eq (f : Cube ι → ℝ) : var f = ∑ S with S ≠ ∅, coeff f S ^ 2 := by
  have h := sum_filter_add_sum_filter_not univ (fun S : Finset ι => S ≠ ∅)
    (fun S => coeff f S ^ 2)
  have h1 : ∑ S : Finset ι with ¬ S ≠ ∅, coeff f S ^ 2 = coeff f ∅ ^ 2 := by
    simp [filter_eq']
  rw [var, mean_sq, ← h, h1, coeff_empty]
  ring

/-! ### Step 4: homomorphisms -/

/-- `χ_S` as a homomorphism from the cube to `{-1,1}`. -/
def chiHom (S : Finset ι) : Cube ι →* ℤˣ where
  toFun x := ∏ i ∈ S, x i
  map_one' := by simp
  map_mul' x y := by simp [prod_mul_distrib]

omit [Fintype ι] [DecidableEq ι] in
lemma sgn_chiHom (S : Finset ι) (x : Cube ι) : sgn (chiHom S x) = chi S x := by
  simp [chiHom, chi, sgn]

/-- The functions `χ_S` are different, since `E(χ_S χ_T) ≠ 1` for `S ≠ T`. -/
lemma chi_injective : Function.Injective (chi : Finset ι → Cube ι → ℝ) := by
  intro S T h
  by_contra hne
  have h1 := mean_chi_mul_chi S T
  have h2 := mean_chi_mul_chi T T
  rw [h, h2] at h1
  simp [hne] at h1

/-- The point with `-1` at the place `i` and `1` elsewhere. -/
def e (i : ι) : Cube ι := Pi.mulSingle i (-1)

/-- Each point is the product of the `e_i` with `x_i = -1`. -/
lemma eq_prod_e (x : Cube ι) : x = ∏ i with x i = -1, e i := by
  funext j
  rw [Finset.prod_apply]
  simp only [e, Pi.mulSingle_apply]
  rw [prod_ite_eq]
  rcases Int.units_eq_one_or (x j) with h | h <;> simp [h]

/-- Every homomorphism from the cube to `{-1,1}` is some `χ_S`. -/
lemma hom_eq_chi (h : Cube ι →* ℤˣ) : ∃ S : Finset ι, h = chiHom S := by
  refine ⟨({i | h (e i) = -1} : Finset ι), MonoidHom.ext fun x => ?_⟩
  -- `h(x)` is `(-1)^k` for the number `k` of the `i ∈ S` with `x_i = -1`
  have h1 : h x = (-1) ^ #{i | x i = -1 ∧ h (e i) = -1} := by
    conv_lhs => rw [eq_prod_e x, map_prod]
    rw [← filter_filter, ← prod_const, prod_filter (fun i => h (e i) = -1)]
    refine prod_congr rfl fun i _ => ?_
    rcases Int.units_eq_one_or (h (e i)) with h2 | h2 <;> simp [h2]
  have h2 : chiHom ({i | h (e i) = -1} : Finset ι) x
      = (-1) ^ #{i | x i = -1 ∧ h (e i) = -1} := by
    change ∏ i with h (e i) = -1, x i = _
    simp only [and_comm (a := x _ = -1)]
    rw [← filter_filter, ← prod_const, prod_filter (fun i => x i = -1)]
    refine prod_congr rfl fun i _ => ?_
    rcases Int.units_eq_one_or (x i) with h2 | h2 <;> simp [h2]
  rw [h1, h2]

/-- Certifies `comb.boolean.expansion.proof`: the Walsh expansion with its uniqueness (a), the
formulas for `E(fg)`, `E(f²)`, `Var(f)` and yes-no functions (b), and the homomorphisms (c). -/
theorem walshExpansion :
    (∀ f : Cube ι → ℝ, f = fun x => ∑ S, coeff f S * chi S x) ∧
    (∀ (f : Cube ι → ℝ) (c : Finset ι → ℝ), (f = fun x => ∑ S, c S * chi S x) →
      ∀ S, c S = coeff f S) ∧
    (∀ f g : Cube ι → ℝ, mean (fun x => f x * g x) = ∑ S, coeff f S * coeff g S) ∧
    (∀ f : Cube ι → ℝ, mean (fun x => f x ^ 2) = ∑ S, coeff f S ^ 2) ∧
    (∀ f : Cube ι → ℝ, var f = ∑ S with S ≠ ∅, coeff f S ^ 2) ∧
    (∀ f : Cube ι → ℝ, YesNo f → ∑ S, coeff f S ^ 2 = 1) ∧
    Function.Injective (chi : Finset ι → Cube ι → ℝ) ∧
    (∀ F : Cube ι → ℝ, (∃ h : Cube ι →* ℤˣ, ∀ x, F x = sgn (h x)) ↔ ∃ S, F = chi S) := by
  refine ⟨fun f => funext (expansion f), fun f c h => coeff_unique (congrFun h), mean_mul,
    mean_sq, var_eq, fun f h => by rw [← mean_sq, h.mean_sq], chi_injective, fun F => ⟨?_, ?_⟩⟩
  · rintro ⟨h, hF⟩
    obtain ⟨S, rfl⟩ := hom_eq_chi h
    exact ⟨S, funext fun x => by rw [hF, sgn_chiHom]⟩
  · rintro ⟨S, rfl⟩
    exact ⟨chiHom S, fun x => (sgn_chiHom S x).symm⟩

end Arche.Lessons.YesNoFunctions.Expansion
