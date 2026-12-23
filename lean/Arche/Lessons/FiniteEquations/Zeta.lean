import Arche.Lessons.FiniteEquations.Diagonal
import Arche.Lessons.FiniteEquations.HasseDavenport
import Arche.Lessons.Partitions.ExpLog
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.FieldTheory.Finite.GaloisField

noncomputable section
open Finset ComplexConjugate
open scoped Classical LinearAlgebra.Projectivization
namespace Arche.Lessons.FiniteEquations.Zeta
open Shared Diagonal

/-- The number of the points of the projective space over `K` with `a₀x₀ⁿ + ⋯ + a_r x_rⁿ = 0`. -/
def points {K : Type*} [Field K] {r : ℕ} (a : Fin (r + 1) → K) (n : ℕ) : ℕ :=
  Nat.card {P : ℙ K (Fin (r + 1) → K) //
    ∀ (v : Fin (r + 1) → K) (hv : v ≠ 0), P = Projectivization.mk K v hv → ∑ i, a i * v i ^ n = 0}

section ground
variable {K : Type*} [Field K] [Fintype K] {r : ℕ}
local notation "Q" => Fintype.card K

/-- Step 1: remove the zero solution and divide by `q - 1`. -/
lemma affine (a : Fin (r + 1) → K) {n : ℕ} (hn : n ≠ 0) :
    Nat.card {x : Fin (r + 1) → K // ∑ i, a i * x i ^ n = 0} = points a n * (Q - 1) + 1 := by
  have scale (u : K) (v : Fin (r + 1) → K) :
      ∑ i, a i * (u • v) i ^ n = u ^ n * ∑ i, a i * v i ^ n := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul, mul_pow]; ring
  have e : points a n * (Q - 1) =
      Nat.card {x : Fin (r + 1) → K // x ≠ 0 ∧ ∑ i, a i * x i ^ n = 0} := by
    rw [points, ← Fintype.card_units, ← Nat.card_eq_fintype_card, ← Nat.card_prod]
    refine Nat.card_eq_of_bijective (fun z => ⟨(z.2 : K) • z.1.1.rep,
      smul_ne_zero z.2.ne_zero z.1.1.rep_ne_zero, ?_⟩) ⟨?_, ?_⟩
    · rw [scale, z.1.2 _ z.1.1.rep_ne_zero z.1.1.mk_rep.symm, mul_zero]
    · rintro ⟨⟨P, hP⟩, u⟩ ⟨⟨R, hR⟩, w⟩ h
      have h : (u : K) • P.rep = (w : K) • R.rep := congrArg Subtype.val h
      have same : P = R := by
        rw [← P.mk_rep, ← R.mk_rep, Projectivization.mk_eq_mk_iff']
        exact ⟨(u : K)⁻¹ * w, by rw [mul_smul, ← h, smul_smul, inv_mul_cancel₀ u.ne_zero, one_smul]⟩
      subst same
      have : u = w := Units.ext (smul_left_injective K P.rep_ne_zero h)
      rw [this]
    · rintro ⟨v, hv, h⟩
      obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep K v hv
      refine ⟨⟨⟨Projectivization.mk K v hv, fun w hw e => ?_⟩, u⁻¹⟩, Subtype.ext ?_⟩
      · obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' K v w hv hw).mp e
        have t0 : t ≠ 0 := by rintro rfl; rw [zero_smul] at ht; exact hv ht.symm
        rw [← ht, scale] at h
        exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero n t0)
      · change ((u⁻¹ : Kˣ) : K) • (Projectivization.mk K v hv).rep = v
        rw [← hu, ← Units.smul_def, inv_smul_smul]
  have zero : ({x : Fin (r + 1) → K | ∑ i, a i * x i ^ n = 0} : Finset (Fin (r + 1) → K)) =
      insert 0 ({x : Fin (r + 1) → K | x ≠ 0 ∧ ∑ i, a i * x i ^ n = 0} : Finset (Fin (r + 1) → K)) := by
    ext x
    by_cases hx : x = 0
    · simp [hx, hn]
    · simp [hx]
  rw [e, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Fintype.card_subtype, zero, card_insert_of_notMem (by simp)]

/-- The families of characters `χ_i ≠ ε` with `χ_i^n = ε` and `χ₀⋯χ_r = ε`. -/
def fam (K : Type*) [Field K] [Fintype K] (r n : ℕ) : Finset (Fin (r + 1) → MulChar K ℂ) :=
  (families K fun _ => n).filter fun χ => ∏ i, χ i = 1

@[simp] lemma mem_fam {n : ℕ} {χ : Fin (r + 1) → MulChar K ℂ} :
    χ ∈ fam K r n ↔ (∀ i, χ i ≠ 1 ∧ χ i ^ n = 1) ∧ ∏ i, χ i = 1 := by simp [fam]

/-- Step 1: the number of the points over one field. -/
lemma ground {ψ : AddChar K ℂ} (hψ : ψ ≠ 1) {n : ℕ} (hn : n ∣ Q - 1) {a : Fin (r + 1) → K}
    (ha : ∀ i, a i ≠ 0) :
    (points a n : ℂ) = ∑ j ∈ range r, (Q : ℂ) ^ j +
      1 / Q * ∑ χ ∈ fam K r n, ∏ i, conj (val (χ i) (a i)) * g ψ (χ i) := by
  have big : 1 < Q := Fintype.one_lt_card
  have n0 : n ≠ 0 := by rintro rfl; rw [zero_dvd_iff] at hn; omega
  have q0 := JacobiSums.q_ne (F := K)
  have q1 : (Q : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast big.ne')
  have f := formula (fun _ => hn) ha 0
  have members : ∑ χ ∈ families K (fun _ : Fin (r + 1) => n),
      (∏ i, conj (val (χ i) (a i))) * J 0 χ =
      ((Q : ℂ) - 1) / Q * ∑ χ ∈ fam K r n, ∏ i, conj (val (χ i) (a i)) * g ψ (χ i) := by
    rw [fam, mul_sum, sum_filter]
    refine sum_congr rfl fun χ hχ => ?_
    obtain ⟨h₁, h₂⟩ := JacobiSums.general hψ fun i => (mem_families.mp hχ i).1
    split_ifs with h
    · rw [(h₂ h).1, prod_mul_distrib]; ring
    · rw [(h₁ h).2.1, mul_zero]
  rw [members, affine a n0, Fintype.card_fin, Nat.add_sub_cancel] at f
  push_cast [Nat.cast_sub big.le] at f
  have geo := geom_sum_mul (Q : ℂ) r
  apply mul_right_cancel₀ q1
  rw [add_mul, geo]
  linear_combination f
end ground

section larger
variable {F : Type*} [Field F] [Fintype F] {K : Type*} [Field K] [Fintype K] [Algebra F K]
local notation "q" => Fintype.card F

/-- The character `χ ∘ N` of the larger field. -/
def up (K : Type*) [Field K] [Fintype K] [Algebra F K] (χ : MulChar F ℂ) : MulChar K ℂ where
  toFun x := χ (Algebra.norm F x)
  map_one' := by rw [map_one, map_one]
  map_mul' x y := by rw [map_mul, map_mul]
  map_nonunit' x hx := by
    rw [isUnit_iff_ne_zero, not_not] at hx
    rw [hx, Algebra.norm_zero, MulChar.map_zero]

omit [Fintype F] in
lemma up_apply (χ : MulChar F ℂ) (x : K) : up K χ x = χ (Algebra.norm F x) := rfl

omit [Fintype F] in
/-- `N` is surjective, so different characters give different ones. -/
lemma up_injective : Function.Injective (up K : MulChar F ℂ → MulChar K ℂ) := fun χ η h => by
  refine MulChar.ext' fun y => ?_
  obtain ⟨x, rfl⟩ := FiniteField.norm_surjective F K y
  exact DFunLike.congr_fun h x

omit [Fintype F] in
lemma up_one : up K (1 : MulChar F ℂ) = 1 := by
  refine MulChar.ext fun x => ?_
  rw [up_apply, MulChar.one_apply x.isUnit, MulChar.one_apply (x.isUnit.map _)]

omit [Fintype F] in
lemma up_mul (χ η : MulChar F ℂ) : up K (χ * η) = up K χ * up K η :=
  MulChar.ext fun x => by simp only [up_apply, MulChar.mul_apply]

/-- The homomorphism `χ ↦ χ ∘ N`. -/
def upHom : MulChar F ℂ →* MulChar K ℂ := ⟨⟨up K, up_one⟩, up_mul⟩

omit [Fintype F] in
lemma up_eq_one {χ : MulChar F ℂ} : up K χ = 1 ↔ χ = 1 :=
  ⟨fun h => up_injective (h.trans up_one.symm), fun h => h ▸ up_one⟩

omit [Fintype F] in
lemma val_up (χ : MulChar F ℂ) (x : K) : val (up K χ) x = val χ (Algebra.norm F x) := by
  by_cases h : χ = 1
  · rw [h, up_one, val_eps, val_eps]
  · rw [val_ne h, val_ne (up_eq_one.not.mpr h), up_apply]

lemma divides {n : ℕ} (hn : n ∣ q - 1) : n ∣ Fintype.card K - 1 := by
  rw [Module.card_eq_pow_finrank (K := F)]
  exact hn.trans (by simpa using Nat.sub_dvd_pow_sub_pow q 1 (Module.finrank F K))

/-- Step 2: the characters of the larger field with `n`-th power `ε` are the `χ ∘ N`. -/
lemma chars_up {n : ℕ} (hn : n ∣ q - 1) : chars K n = (chars F n).image (up K) := by
  symm
  refine eq_of_subset_of_card_le (fun η h => ?_) ?_
  · obtain ⟨χ, hχ, rfl⟩ := mem_image.mp h
    rw [mem_chars] at hχ ⊢
    change upHom χ ^ n = 1
    rw [← map_pow, hχ, map_one]
  · rw [card_image_of_injective _ up_injective, card_chars hn, card_chars (divides hn)]

lemma fam_up {r n : ℕ} (hn : n ∣ q - 1) (w : (Fin (r + 1) → MulChar K ℂ) → ℂ) :
    ∑ η ∈ fam K r n, w η = ∑ χ ∈ fam F r n, w fun i => up K (χ i) := by
  have prod (χ : Fin (r + 1) → MulChar F ℂ) : ∏ i, up K (χ i) = up K (∏ i, χ i) :=
    (map_prod upHom χ univ).symm
  have pow (χ : MulChar F ℂ) : up K χ ^ n = up K (χ ^ n) := (map_pow upHom χ n).symm
  symm
  refine sum_bij (fun χ _ i => up K (χ i)) (fun χ hχ => ?_)
    (fun χ _ η _ h => funext fun i => up_injective (congrFun h i)) (fun η hη => ?_) fun _ _ => rfl
  · simpa only [mem_fam, prod, pow, up_eq_one, ne_eq] using hχ
  · have lift (i : Fin (r + 1)) : ∃ χ : MulChar F ℂ, up K χ = η i := by
      have := mem_chars.mpr ((mem_fam.mp hη).1 i).2
      rw [chars_up hn] at this
      obtain ⟨χ, _, h⟩ := mem_image.mp this
      exact ⟨χ, h⟩
    choose χ hχ using lift
    obtain rfl : (fun i => up K (χ i)) = η := funext hχ
    refine ⟨χ, ?_, rfl⟩
    simpa only [mem_fam, prod, pow, up_eq_one, ne_eq] using hη

/-- The number `α` of a family of characters. -/
def alpha {r : ℕ} (ψ : AddChar F ℂ) (a : Fin (r + 1) → F) (χ : Fin (r + 1) → MulChar F ℂ) : ℂ :=
  (-1) ^ (r + 1) * (1 / q) * ∏ i, conj (val (χ i) (a i)) * g ψ (χ i)

/-- Step 2: `|α| = q^{(r-1)/2}`. -/
lemma alpha_size {r n : ℕ} {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {a : Fin (r + 1) → F} (ha : ∀ i, a i ≠ 0)
    {χ : Fin (r + 1) → MulChar F ℂ} (hχ : χ ∈ fam F r n) :
    ‖alpha ψ a χ‖ = (q : ℝ) ^ (((r : ℝ) - 1) / 2) := by
  have q0 := JacobiSums.q_pos (F := F)
  have one : ∏ i, ‖val (χ i) (a i)‖ = 1 := prod_eq_one fun i _ => norm_val _ (ha i)
  have size := JacobiSums.size hψ fun i => ((mem_fam.mp hχ).1 i).1
  rw [norm_prod] at size
  rw [alpha, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_prod]
  simp only [norm_mul, Complex.norm_conj]
  rw [prod_mul_distrib, one, one_mul, size, norm_div, norm_one, Complex.norm_natCast, one_div,
    ← Real.rpow_neg_one, ← Real.rpow_add q0, Fintype.card_fin]
  congr 1; push_cast; ring

/-- Step 2: the member of a family over the larger field is `(-1)^{r+1} α^s`. -/
lemma member {r : ℕ} (ψ : AddChar F ℂ) (a : Fin (r + 1) → F) {χ : Fin (r + 1) → MulChar F ℂ}
    (hχ : ∀ i, χ i ≠ 1) :
    1 / (Fintype.card K : ℂ) * ∏ i, conj (val (up K (χ i)) (algebraMap F K (a i))) *
      g (ψ.compAddMonoidHom (Algebra.trace F K).toAddMonoidHom) (up K (χ i)) =
    (-1) ^ (r + 1) * alpha ψ a χ ^ Module.finrank F K := by
  have gs (i : Fin (r + 1)) : g (ψ.compAddMonoidHom (Algebra.trace F K).toAddMonoidHom) (up K (χ i)) =
      -(-g ψ (χ i)) ^ Module.finrank F K := by
    rw [← HasseDavenport.general ψ (χ i) (hχ i) (K := K), neg_neg, g]
    exact sum_congr rfl fun x _ => by rw [val_up]; rfl
  simp only [gs, val_up, Algebra.norm_algebraMap, val_pow, map_pow]
  rw [Module.card_eq_pow_finrank (K := F) (V := K), alpha]
  generalize Module.finrank F K = s
  have each (i : Fin (r + 1)) : conj (val (χ i) (a i)) ^ s * -(-g ψ (χ i)) ^ s =
      -1 * (-1 * (conj (val (χ i) (a i)) * g ψ (χ i))) ^ s := by
    rw [mul_pow, mul_pow, neg_pow (g ψ (χ i))]; ring
  simp only [each]
  rw [prod_mul_distrib, prod_pow, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  push_cast
  rw [mul_pow, mul_pow, mul_pow, one_div, one_div, inv_pow]
  ring

/-- Step 2: the formula over the field of degree `s`. -/
lemma larger {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {r n : ℕ} (hn : n ∣ q - 1) {a : Fin (r + 1) → F}
    (ha : ∀ i, a i ≠ 0) :
    (points (fun i => algebraMap F K (a i)) n : ℂ) =
      ∑ j ∈ range r, (q : ℂ) ^ (j * Module.finrank F K) +
        (-1) ^ (r + 1) * ∑ χ ∈ fam F r n, alpha ψ a χ ^ Module.finrank F K := by
  have hψ' : ψ.compAddMonoidHom (Algebra.trace F K).toAddMonoidHom ≠ 1 := by
    intro h
    refine hψ (DFunLike.ext _ _ fun y => ?_)
    obtain ⟨x, rfl⟩ := Algebra.trace_surjective F K y
    exact DFunLike.congr_fun h x
  rw [ground hψ' (divides hn) fun i => (map_ne_zero _).mpr (ha i), fam_up hn, mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl fun j _ => ?_
    rw [Module.card_eq_pow_finrank (K := F) (V := K)]
    push_cast
    rw [← pow_mul, mul_comm]
  · exact sum_congr rfl fun χ hχ => member ψ a fun i => ((mem_fam.mp hχ).1 i).1
end larger

section rational
open PowerSeries Partitions.ExpLog
local notation "δ" => PowerSeries.derivative

/-- The series `∑ (βY)^s / s` over `s ≥ 1`. -/
def geo (β : ℂ) : ℂ⟦X⟧ := PowerSeries.mk fun s => β ^ s / s

lemma geo_zero (β : ℂ) : constantCoeff (geo β) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, geo, coeff_mk]; simp

/-- Step 3: `exp(∑ (βY)^s / s) = 1 / (1 - βY)`. -/
lemma exp_geo (β : ℂ) : E (geo β) * (1 - C β * X) = 1 := by
  have d : δ (geo β) * (1 - C β * X) = C β := by
    ext n
    have c (n : ℕ) : coeff n (δ (geo β)) = β ^ (n + 1) := by
      rw [coeff_derivative, geo, coeff_mk]
      have : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
      push_cast
      field_simp
    rw [mul_sub, mul_one, ← mul_assoc, map_sub]
    cases n with
    | zero => simp [c]
    | succ n => rw [coeff_succ_mul_X, coeff_mul_C, c, c, coeff_C, ite_eq_right n.succ_ne_zero]; ring
  apply determined
  · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, de (geo_zero β), map_sub, derivative_one,
      derivative_C_mul_X]
    linear_combination E (geo β) * d
  · rw [map_mul, ec (geo_zero β)]; simp

lemma exp_zero : E (0 : ℂ⟦X⟧) = 1 := by
  apply determined
  · rw [de (map_zero _), map_zero, mul_zero, derivative_one]
  · rw [ec (map_zero _), map_one]

lemma exp_add {A B : ℂ⟦X⟧} (hA : constantCoeff A = 0) (hB : constantCoeff B = 0) :
    E (A + B) = E A * E B := (laws hA hB (map_one _) (map_one _)).1

lemma exp_sum {ι : Type*} (t : Finset ι) (β : ι → ℂ) :
    constantCoeff (∑ i ∈ t, geo (β i)) = 0 ∧
      E (∑ i ∈ t, geo (β i)) * ∏ i ∈ t, (1 - C (β i) * X) = 1 := by
  have z (t : Finset ι) : constantCoeff (∑ i ∈ t, geo (β i)) = 0 := by
    rw [map_sum]; exact sum_eq_zero fun i _ => geo_zero _
  refine ⟨z t, ?_⟩
  induction t using Finset.induction_on with
  | empty => simp [exp_zero]
  | insert i t hi ih =>
    rw [sum_insert hi, prod_insert hi, exp_add (geo_zero _) (z t)]
    linear_combination (E (∑ i ∈ t, geo (β i)) * ∏ i ∈ t, (1 - C (β i) * X)) * exp_geo (β i) + ih

/-- Step 3: the exponential series of the numbers of points. -/
lemma rational {r m : ℕ} (Q : ℂ) (α : Fin m → ℂ) (N : ℕ → ℂ)
    (hN : ∀ s, 1 ≤ s → N s = ∑ j ∈ range r, Q ^ (j * s) + (-1) ^ (r + 1) * ∑ i, α i ^ s) :
    (exp ℂ).subst (PowerSeries.mk fun s => N s / s) =
      (if Even r then ∏ i, (1 - C (α i) * X) else (∏ i, (1 - C (α i) * X))⁻¹) *
        (∏ j ∈ range r, (1 - C (Q ^ j) * X))⁻¹ := by
  obtain ⟨zA, eA⟩ := exp_sum (range r) fun j => Q ^ j
  obtain ⟨zB, eB⟩ := exp_sum univ α
  set A := ∑ j ∈ range r, geo (Q ^ j)
  set B := ∑ i, geo (α i)
  have split : (PowerSeries.mk fun s => N s / s) = A + C ((-1) ^ (r + 1)) * B := by
    ext s
    rw [coeff_mk, map_add, coeff_C_mul, map_sum, map_sum]
    simp only [geo, coeff_mk]
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp
    · rw [hN s hs, add_div, mul_div_assoc, sum_div, sum_div]
      simp only [pow_mul]
  have unit {A P : ℂ⟦X⟧} (h : E A * P = 1) (z : constantCoeff A = 0) : E A = P⁻¹ := by
    have c := congrArg constantCoeff h
    rw [map_mul, ec z, one_mul, map_one] at c
    have : P * P⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by rw [c]; exact one_ne_zero)
    linear_combination P⁻¹ * h - E A * this
  change E _ = _
  rw [split]
  split_ifs with hr
  · have neg : C ((-1 : ℂ) ^ (r + 1)) * B = -B := by rw [hr.add_one.neg_one_pow]; simp
    have zB' : constantCoeff (-B) = 0 := by rw [map_neg, zB, neg_zero]
    have inv : E B * E (-B) = 1 := by rw [← exp_add zB zB', add_neg_cancel, exp_zero]
    rw [neg, exp_add zA zB', unit eA zA]
    linear_combination (∏ j ∈ range r, (1 - C (Q ^ j) * X))⁻¹ *
      ((∏ i, (1 - C (α i) * X)) * inv - E (-B) * eB)
  · have pos : C ((-1 : ℂ) ^ (r + 1)) * B = B := by
      rw [(Nat.not_even_iff_odd.mp hr).add_one.neg_one_pow]; simp
    rw [pos, exp_add zA zB, unit eA zA, unit eB zB, mul_comm]
end rational

/-- nt.finite-equations.zeta.proof. `N s` is the number of the points over any field `K` of degree
`s` over `F`. The last clause has the exponent `(-1)^r` of the numerator as two cases. -/
theorem zeta (F : Type*) [Field F] [Fintype F] {n r : ℕ} (hn : n ∣ Fintype.card F - 1) (_hr : 1 ≤ r)
    (a : Fin (r + 1) → F) (ha : ∀ i, a i ≠ 0) :
    ∃ N : ℕ → ℕ,
      (∀ s, 1 ≤ s →
        (∃ (K : Type) (_ : Field K) (_ : Finite K) (_ : Algebra F K), Module.finrank F K = s) ∧
        ∀ (K : Type*) [Field K] [Finite K] [Algebra F K], Module.finrank F K = s →
          points (fun i => algebraMap F K (a i)) n = N s) ∧
      ∃ (m : ℕ) (α : Fin m → ℂ),
        (∀ i, ‖α i‖ = (Fintype.card F : ℝ) ^ (((r : ℝ) - 1) / 2)) ∧
        (∀ s, 1 ≤ s → (N s : ℂ) =
          ∑ j ∈ range r, (Fintype.card F : ℂ) ^ (j * s) + (-1) ^ (r + 1) * ∑ i, α i ^ s) ∧
        (PowerSeries.exp ℂ).subst (PowerSeries.mk fun s => (N s : ℂ) / s) =
          (if Even r then ∏ i, (1 - PowerSeries.C (α i) * PowerSeries.X)
            else (∏ i, (1 - PowerSeries.C (α i) * PowerSeries.X))⁻¹) *
          (∏ j ∈ range r, (1 - PowerSeries.C ((Fintype.card F : ℂ) ^ j) * PowerSeries.X))⁻¹ := by
  obtain ⟨p, hp⟩ := CharP.exists F
  have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  let := ZMod.algebra F p
  have hψ := psi_ne_one F p
  let e := (fam F r n).equivFin
  let α : Fin (fam F r n).card → ℂ := fun i => alpha (psi F p) a (e.symm i).1
  have sums (s : ℕ) : ∑ i, α i ^ s = ∑ χ ∈ fam F r n, alpha (psi F p) a χ ^ s := by
    rw [← sum_coe_sort (fam F r n)]
    exact e.symm.sum_comp fun χ => alpha (psi F p) a χ.1 ^ s
  let N : ℕ → ℕ := fun s => if h : s = 0 then 0 else
    have : NeZero s := ⟨h⟩
    points (fun i => algebraMap F (FiniteField.Extension F p s) (a i)) n
  have formula (s : ℕ) (hs : 1 ≤ s) : (N s : ℂ) =
      ∑ j ∈ range r, (Fintype.card F : ℂ) ^ (j * s) + (-1) ^ (r + 1) * ∑ i, α i ^ s := by
    have h : s ≠ 0 := by omega
    have : NeZero s := ⟨h⟩
    let := Fintype.ofFinite (FiniteField.Extension F p s)
    have l := larger (K := FiniteField.Extension F p s) hψ hn ha
    rw [FiniteField.finrank_extension] at l
    rw [sums, ← l]
    simp only [N, dite_eq_right h]
  refine ⟨N, fun s hs => ⟨?_, ?_⟩, _, α, fun i => alpha_size hψ ha (e.symm i).2, formula,
    rational _ α (fun s => (N s : ℂ)) formula⟩
  · have : NeZero s := ⟨by omega⟩
    exact ⟨FiniteField.Extension F p s, inferInstance, inferInstance, inferInstance,
      FiniteField.finrank_extension F p s⟩
  · intro K _ _ _ hK
    let := Fintype.ofFinite K
    have l := larger (K := K) hψ hn ha
    rw [hK, ← sums, ← formula s hs] at l
    exact_mod_cast l

end Arche.Lessons.FiniteEquations.Zeta
