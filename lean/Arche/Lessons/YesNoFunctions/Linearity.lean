import Arche.Lessons.YesNoFunctions.Expansion
import Mathlib.Algebra.Module.ZMod

/-! The linearity test for functions on `F₂ⁿ`, carried over to functions on the cube. -/
namespace Arche.Lessons.YesNoFunctions.Linearity
open Finset hiding inf
open Shared Expansion

variable {n : ℕ}

/-- The space `F₂ⁿ`. -/
abbrev V (n : ℕ) := Fin n → ZMod 2

/-- The probability that the test accepts `g`, for uniform and independent `x`, `y`. -/
noncomputable def acceptance (g : V n → ZMod 2) : ℝ :=
  (univ.filter fun p : V n × V n => g p.1 + g p.2 = g (p.1 + p.2)).card / Fintype.card (V n × V n)

/-- The probability that `g x ≠ ℓ x`, for a uniform `x`. -/
noncomputable def distance (g l : V n → ZMod 2) : ℝ :=
  (univ.filter fun x => g x ≠ l x).card / Fintype.card (V n)

/-! ### Elements of `F₂` as signs -/

/-- `0` becomes `1`, and `1` becomes `-1`. -/
def sign : ZMod 2 ≃ ℤˣ where
  toFun a := if a = 0 then 1 else -1
  invFun u := if u = 1 then 0 else 1
  left_inv := by decide
  right_inv := by decide

lemma sign_add (a b : ZMod 2) : sign (a + b) = sign a * sign b := by revert a b; decide
lemma sign_symm_mul (u v : ℤˣ) : sign.symm (u * v) = sign.symm u + sign.symm v := by
  revert u v; decide

/-- `F₂ⁿ` becomes the cube. -/
def toCube : V n ≃ Cube (Fin n) := Equiv.arrowCongr (Equiv.refl _) sign

/-- Sums become products. -/
lemma toCube_add (x y : V n) : toCube (x + y) = toCube x * toCube y :=
  funext fun i => sign_add (x i) (y i)

lemma toCube_symm_mul (x y : Cube (Fin n)) :
    toCube.symm (x * y) = toCube.symm x + toCube.symm y :=
  funext fun i => sign_symm_mul (x i) (y i)

/-- The yes-no function that belongs to `g`. -/
def signed (g : V n → ZMod 2) (x : Cube (Fin n)) : ℝ := sgn (sign (g (toCube.symm x)))

lemma signed_yesNo (g : V n → ZMod 2) : YesNo (signed g) := fun _ => sgn_eq _

lemma card_V : (Fintype.card (V n) : ℝ) = 2 ^ Fintype.card (Fin n) := by simp

/-- A mean over `F₂ⁿ` is a mean over the cube. -/
lemma mean_V (F : V n → ℝ) : (∑ x, F x) / Fintype.card (V n) = mean fun x => F (toCube.symm x) := by
  rw [mean, card_V, toCube.symm.sum_comp F]

/-! ### Step 1: linear maps and coefficients -/

/-- A linear map becomes one of the functions `χ_S`. -/
lemma linear_chi (l : V n →ₗ[ZMod 2] ZMod 2) : ∃ S, signed l = chi S := by
  let h : Cube (Fin n) →* ℤˣ := MonoidHom.mk' (fun x => sign (l (toCube.symm x))) fun x y => by
    rw [toCube_symm_mul, map_add, sign_add]
  exact (walshExpansion.2.2.2.2.2.2.2 (signed l)).mp ⟨h, fun _ => rfl⟩

/-- Each `χ_S` belongs to a linear map, since a homomorphism of groups is linear over `F₂`. -/
lemma chi_linear (S : Finset (Fin n)) : ∃ l : V n →ₗ[ZMod 2] ZMod 2, signed l = chi S := by
  obtain ⟨h, hh⟩ := (walshExpansion.2.2.2.2.2.2.2 (chi S)).mpr ⟨S, rfl⟩
  let a : V n →+ ZMod 2 := AddMonoidHom.mk' (fun x => sign.symm (h (toCube x))) fun x y => by
    rw [toCube_add, map_mul, sign_symm_mul]
  refine ⟨a.toZModLinearMap 2, funext fun x => ?_⟩
  rw [hh]
  simp [signed, a]

/-- The product of two signs is `1` if they agree, and `-1` otherwise. -/
lemma product_sign (a b : ZMod 2) :
    sgn (sign a) * sgn (sign b) = 1 - 2 * if a ≠ b then 1 else 0 := by
  by_cases h : a = b
  · subst h; simp
  · have : sign b = -sign a := by revert a b; decide
    rw [this]; simp [h]; norm_num

/-- The distance of `g` from the linear map that belongs to `S` is `(1 - f̂(S))/2`. -/
lemma distance_eq (g l : V n → ZMod 2) {S : Finset (Fin n)} (hl : signed l = chi S) :
    distance g l = (1 - coeff (signed g) S) / 2 := by
  have d : distance g l = mean fun x => if g (toCube.symm x) ≠ l (toCube.symm x) then 1 else 0 := by
    rw [← mean_V fun x => if g x ≠ l x then 1 else 0, distance, card_filter]; push_cast; rfl
  have c : coeff (signed g) S
      = 1 - 2 * mean fun x => if g (toCube.symm x) ≠ l (toCube.symm x) then 1 else 0 := by
    rw [coeff, ← hl]
    simp only [signed, product_sign]
    rw [mean_sub, mean_const, mean_const_mul]
  rw [d, c]; ring

/-! ### Step 2: the probability of acceptance -/

/-- The three factors are expanded; only the terms with `S = U = T` remain. -/
lemma triple (f : Cube (Fin n) → ℝ) :
    (mean fun x => mean fun y => f x * f y * f (x * y)) = ∑ S, coeff f S ^ 3 := by
  have expand (x y : Cube (Fin n)) : f x * f y * f (x * y)
      = ∑ S, ∑ T, ∑ U, coeff f S * coeff f T * coeff f U
          * ((chi S x * chi U x) * (chi T y * chi U y)) := by
    conv_lhs => rw [expansion f x, expansion f y, expansion f (x * y), sum_mul_sum, sum_mul]
    refine sum_congr rfl fun S _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun T _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun U _ => ?_
    rw [chi_mul]; ring
  have means : (mean fun x => mean fun y => f x * f y * f (x * y))
      = ∑ S, ∑ T, ∑ U, coeff f S * coeff f T * coeff f U
          * ((mean fun x => chi S x * chi U x) * mean fun y => chi T y * chi U y) := by
    simp only [expand, mean_sum, mean_const_mul, mean_mul_const]
  rw [means]
  simp only [mean_chi_mul_chi]
  refine sum_congr rfl fun S _ => ?_
  rw [sum_eq_single S]
  · rw [sum_eq_single S]
    · simp; ring
    · intro U _ h; simp [h.symm]
    · simp
  · intro T _ h
    refine sum_eq_zero fun U _ => ?_
    by_cases e : S = U
    · subst e; simp [h]
    · simp [e]
  · simp

lemma acceptance_mean (g : V n → ZMod 2) :
    acceptance g = 1 / 2 + 1 / 2 *
      mean fun x => mean fun y => signed g x * signed g y * signed g (x * y) := by
  have value (x y : V n) :
      (if g x + g y = g (x + y) then (1 : ℝ) else 0)
        = 1 / 2 + 1 / 2 * (sgn (sign (g x)) * sgn (sign (g y)) * sgn (sign (g (x + y)))) := by
    rw [← sgn_mul, ← sign_add, product_sign]
    by_cases h : g x + g y = g (x + y) <;> simp [h] <;> norm_num
  have two : acceptance g = (∑ x, (∑ y, if g x + g y = g (x + y) then (1 : ℝ) else 0)
      / Fintype.card (V n)) / Fintype.card (V n) := by
    rw [acceptance, card_filter, Fintype.sum_prod_type, Fintype.card_prod, ← sum_div]
    push_cast
    rw [div_div]
  rw [two]
  simp only [mean_V, value]
  simp only [mean_add, mean_const, mean_const_mul, signed, toCube_symm_mul]

/-- Step 2: the test accepts with probability `½ + ½ ∑ f̂(S)³`. -/
lemma acceptance_eq (g : V n → ZMod 2) :
    acceptance g = 1 / 2 + 1 / 2 * ∑ S, coeff (signed g) S ^ 3 := by
  rw [acceptance_mean, triple]

/-! ### Step 3: a large coefficient -/

lemma close (g : V n → ZMod 2) {ε : ℝ} (h : acceptance g = 1 - ε) :
    ∃ l : V n →ₗ[ZMod 2] ZMod 2, distance g l ≤ ε := by
  have cubes : ∑ S, coeff (signed g) S ^ 3 = 1 - 2 * ε := by
    have := acceptance_eq g; linarith
  have squares : ∑ S, coeff (signed g) S ^ 2 = 1 := by
    rw [← mean_sq, (signed_yesNo g).mean_sq]
  obtain ⟨S, -, largest⟩ := exists_max_image univ (coeff (signed g)) univ_nonempty
  have m : 1 - 2 * ε ≤ coeff (signed g) S := by
    calc 1 - 2 * ε = ∑ T, coeff (signed g) T ^ 3 := cubes.symm
      _ ≤ ∑ T, coeff (signed g) S * coeff (signed g) T ^ 2 := by
          refine sum_le_sum fun T _ => ?_
          rw [pow_succ']
          exact mul_le_mul_of_nonneg_right (largest T (mem_univ T)) (sq_nonneg _)
      _ = coeff (signed g) S := by rw [← mul_sum, squares, mul_one]
  obtain ⟨l, hl⟩ := chi_linear S
  exact ⟨l, by rw [distance_eq g l hl]; linarith⟩

/-! ### Step 4: the converse -/

/-- If each `φ x` is a bijective function of `y`, a point `φ x y` is uniformly distributed. -/
lemma uniform (φ : V n → V n ≃ V n) (B : Finset (V n)) :
    (univ.filter fun p : V n × V n => φ p.1 p.2 ∈ B).card = Fintype.card (V n) * B.card := by
  rw [card_filter, Fintype.sum_prod_type, ← card_univ]
  symm
  refine (sum_const_nat fun x _ => ?_).symm
  rw [(φ x).sum_comp fun y => if y ∈ B then 1 else 0]; simp

lemma converse (g : V n → ZMod 2) (l : V n →ₗ[ZMod 2] ZMod 2) :
    1 - 3 * distance g l ≤ acceptance g := by
  let B : Finset (V n) := univ.filter fun x => g x ≠ l x
  let N := Fintype.card (V n)
  let yes := univ.filter fun p : V n × V n => g p.1 + g p.2 = g (p.1 + p.2)
  let B₁ := univ.filter fun p : V n × V n => p.1 ∈ B
  let B₂ := univ.filter fun p : V n × V n => p.2 ∈ B
  let B₃ := univ.filter fun p : V n × V n => p.1 + p.2 ∈ B
  have c₂ : B₂.card = N * B.card := uniform (fun _ => Equiv.refl _) B
  have c₃ : B₃.card = N * B.card := uniform (fun x => Equiv.addLeft x) B
  have c₁ : B₁.card = N * B.card := by
    rw [← c₂]
    exact card_equiv (Equiv.prodComm _ _) fun p => by simp [B₁, B₂]
  -- outside the three sets `g` and `ℓ` agree at all three points, and the test accepts
  have cover : (univ : Finset (V n × V n)) ⊆ yes ∪ (B₁ ∪ B₂ ∪ B₃) := by
    rintro ⟨x, y⟩ -
    by_cases h₁ : g x = l x
    · by_cases h₂ : g y = l y
      · by_cases h₃ : g (x + y) = l (x + y)
        · have : g x + g y = g (x + y) := by rw [h₁, h₂, h₃, map_add]
          simp [yes, this]
        · have : (x, y) ∈ B₃ := by simpa only [B₃, B, mem_filter, mem_univ, true_and] using h₃
          simp only [mem_union, this, or_true]
      · simp [B₂, B, h₂]
    · simp [B₁, B, h₁]
  have count : N * N ≤ yes.card + 3 * (N * B.card) := by
    have a := card_le_card cover
    have b := card_union_le yes (B₁ ∪ B₂ ∪ B₃)
    have c := card_union_le (B₁ ∪ B₂) B₃
    have d := card_union_le B₁ B₂
    have e : (univ : Finset (V n × V n)).card = N * N := by rw [card_univ, Fintype.card_prod]
    omega
  have p : (0 : ℝ) < N := by exact_mod_cast Fintype.card_pos
  have count' : (N : ℝ) * N ≤ yes.card + 3 * (N * B.card) := by exact_mod_cast count
  change 1 - 3 * ((B.card : ℝ) / N) ≤ (yes.card : ℝ) / (Fintype.card (V n × V n) : ℕ)
  rw [Fintype.card_prod, Nat.cast_mul, le_div_iff₀ (mul_pos p p)]
  have : (1 - 3 * ((B.card : ℝ) / N)) * (N * N) = N * N - 3 * (N * B.card) := by field_simp
  linarith

/-- comb.boolean.linearity.proof: parts (a) and (b) for functions on `F₂ⁿ`. -/
theorem linearity (g : V n → ZMod 2) :
    (∀ ε : ℝ, acceptance g = 1 - ε → ∃ l : V n →ₗ[ZMod 2] ZMod 2, distance g l ≤ ε) ∧
    ∀ δ : ℝ, (∃ l : V n →ₗ[ZMod 2] ZMod 2, distance g l = δ) → 1 - 3 * δ ≤ acceptance g :=
  ⟨fun _ => close g, fun _ ⟨l, h⟩ => h ▸ converse g l⟩

/-! ### Remarks -/

/-- Two different linear maps differ at exactly half of all points. -/
lemma half_apart {l k : V n →ₗ[ZMod 2] ZMod 2} (h : l ≠ k) : distance l k = 1 / 2 := by
  obtain ⟨S, hS⟩ := linear_chi l
  obtain ⟨T, hT⟩ := linear_chi k
  have ne : S ≠ T := by
    rintro rfl
    refine h (LinearMap.ext fun x => sign.injective (sgn_injective ?_))
    simpa [signed] using congrFun (hS.trans hT.symm) (toCube x)
  rw [distance_eq l k hT, hS, coeff, mean_chi_mul_chi, ite_eq_right ne]; norm_num

/-- If `ε < ¼`, only one linear map has a distance of at most `ε` from `g`. -/
theorem unique (g : V n → ZMod 2) {l k : V n →ₗ[ZMod 2] ZMod 2} (hl : distance g l < 1 / 4)
    (hk : distance g k < 1 / 4) : l = k := by
  by_contra h
  have e := half_apart h
  have t : distance l k ≤ distance g l + distance g k := by
    unfold distance
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    norm_cast
    refine (card_le_card fun x hx => ?_).trans (card_union_le _ _)
    simp only [mem_filter, mem_univ, true_and, mem_union] at hx ⊢
    by_contra! c
    exact hx (c.1.symm.trans c.2)
  linarith

end Arche.Lessons.YesNoFunctions.Linearity
