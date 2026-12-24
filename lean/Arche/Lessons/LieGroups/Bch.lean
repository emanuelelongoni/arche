import Mathlib
import TauCeti.RingTheory.Nilpotent.Log
import Arche.Lessons.LieGroups.Derivative

noncomputable section
namespace Arche.Lessons.LieGroups.Bch
open PowerSeries Finset
open scoped TensorProduct Nat

/-! ### Series whose coefficient of `T^n` is the part of degree `n` -/

section Series
variable {R S : Type*} [Ring R] [Algebra ℚ R] [Ring S] [Algebra ℚ S]

/-- The exponential series of a letter `x`; the part `xⁿ/n!` has the degree `n`. -/
def E (x : R) : R⟦X⟧ := mk fun n => ((n ! : ℚ)⁻¹) • x ^ n

/-- The part of degree `n` of `ln g = ∑ (-1)^(k-1) (g-1)^k / k`. If `g` has the constant term `1`,
only the powers with `k ≤ n` contribute to it. -/
def Lg (g : R⟦X⟧) : R⟦X⟧ :=
  mk fun n => ∑ k ∈ range (n + 1), ((-1 : ℚ) ^ (k + 1) / k) • coeff n ((g - 1) ^ k)

lemma E_zero (x : R) : coeff 0 (E x) = 1 := by simp [E]

lemma E_add {x y : R} (h : Commute x y) : E (x + y) = E x * E y := by
  ext n
  rw [coeff_mul, E, coeff_mk, h.add_pow', smul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [E, E, coeff_mk, coeff_mk, smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
  congr 1
  rw [← mem_antidiagonal.mp hp, Nat.choose_symm_add, Nat.add_choose, Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial_add _ _)
    (by positivity)]
  push_cast
  field_simp

lemma map_E (f : R →ₐ[ℚ] S) (x : R) : map (f : R →+* S) (E x) = E (f x) := by
  ext n; simp [E]

omit [Algebra ℚ R] in
lemma comm_series {f g : R⟦X⟧} (h : ∀ m n, Commute (coeff m f) (coeff n g)) : Commute f g := by
  ext n
  rw [coeff_mul, coeff_mul, ← Nat.sum_antidiagonal_swap]
  exact sum_congr rfl fun p _ => (h _ _).eq

omit [Algebra ℚ R] in
/-- A power `w^k` of a series without a constant term has no part of a degree below `k`. -/
lemma low_zero {w : R⟦X⟧} (h : coeff 0 w = 0) (k m : ℕ) (hm : m < k) : coeff m (w ^ k) = 0 := by
  induction k generalizing m with
  | zero => omega
  | succ k ih =>
    rw [pow_succ, coeff_mul]
    refine sum_eq_zero fun p hp => ?_
    have hp := mem_antidiagonal.mp hp
    rcases Nat.eq_zero_or_pos p.2 with h2 | h2
    · rw [h2, h, mul_zero]
    · rw [ih p.1 (by omega), zero_mul]

lemma map_Lg (f : R →ₐ[ℚ] S) (g : R⟦X⟧) :
    map (f : R →+* S) (Lg g) = Lg (map (f : R →+* S) g) := by
  ext n
  have e (k : ℕ) : (map (f : R →+* S) g - 1) ^ k = map (f : R →+* S) ((g - 1) ^ k) := by simp
  rw [coeff_map, Lg, Lg, coeff_mk, coeff_mk, RingHom.coe_coe, map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [map_smul, e, coeff_map, RingHom.coe_coe]

/-- Series that agree up to the degree `N`. -/
def cut (R : Type*) [Ring R] (N : ℕ) : RingCon R⟦X⟧ where
  r f g := ∀ k ≤ N, coeff k f = coeff k g
  iseqv := ⟨fun _ _ _ => rfl, fun h k hk => (h k hk).symm, fun h h' k hk => (h k hk).trans (h' k hk)⟩
  add' h h' k hk := by rw [map_add, map_add, h k hk, h' k hk]
  mul' h h' k hk := by
    rw [coeff_mul, coeff_mul]
    refine sum_congr rfl fun p hp => ?_
    have hp := mem_antidiagonal.mp hp
    rw [h _ (by omega), h' _ (by omega)]

omit [Algebra ℚ R] in
lemma cut_eq {N : ℕ} {f g : R⟦X⟧} :
    (cut R N).mk' f = (cut R N).mk' g ↔ ∀ k ≤ N, coeff k f = coeff k g :=
  (cut R N).eq

omit [Algebra ℚ R] in
lemma cut_nil {N : ℕ} {g : R⟦X⟧} (h : coeff 0 g = 1) :
    ((cut R N).mk' g - 1) ^ (N + 1) = 0 := by
  have w : coeff 0 (g - 1) = 0 := by rw [map_sub, h, coeff_zero_one, sub_self]
  rw [← map_one (cut R N).mk', ← map_sub, ← map_pow, ← map_zero (cut R N).mk', cut_eq]
  intro k hk
  rw [low_zero w _ _ (by omega), map_zero]

/-- Up to the degree `N`, the series is the finite logarithm of a unipotent element. -/
lemma cut_Lg {N : ℕ} {g : R⟦X⟧} (h : coeff 0 g = 1) :
    (cut R N).mk' (Lg g) = IsNilpotent.log ((cut R N).mk' g) := by
  have w : coeff 0 (g - 1) = 0 := by rw [map_sub, h, coeff_zero_one, sub_self]
  rw [IsNilpotent.log_eq_sum (cut_nil h)]
  have e : ∑ i ∈ range (N + 1), ((-1 : ℚ) ^ (i + 1) / i) • ((cut R N).mk' g - 1) ^ i =
      (cut R N).mk' (∑ i ∈ range (N + 1), ((-1 : ℚ) ^ (i + 1) / i) • (g - 1) ^ i) := by
    rw [map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← map_one (cut R N).mk', ← map_sub, ← map_pow]
    rfl
  rw [e, cut_eq]
  intro k hk
  rw [Lg, coeff_mk, map_sum]
  simp only [coeff_smul]
  refine sum_subset (range_mono (by omega)) fun i _ hi => ?_
  rw [low_zero w _ _ (by simpa using hi), smul_zero]

/-- The logarithm of a product of two commuting series is the sum of the logarithms. -/
lemma Lg_mul {f g : R⟦X⟧} (c : Commute f g) (hf : coeff 0 f = 1) (hg : coeff 0 g = 1) :
    Lg (f * g) = Lg f + Lg g := by
  ext n
  have hfg : coeff 0 (f * g) = 1 := by simp [coeff_mul, hf, hg]
  refine cut_eq.mp ?_ n le_rfl
  rw [cut_Lg hfg, map_add, cut_Lg hf, cut_Lg hg, map_mul]
  exact IsNilpotent.log_mul_of_commute (c.map (cut R n).mk') ⟨_, cut_nil hf⟩ ⟨_, cut_nil hg⟩

end Series

/-! ### The free algebra in two letters -/

/-- Polynomials with rational coefficients in two letters that do not commute. -/
abbrev F := FreeAlgebra ℚ (Fin 2)

/-- The letters. -/
abbrev l (i : Fin 2) : F := FreeAlgebra.ι ℚ i

/-- The homomorphism that doubles the letters. -/
def Δ : F →ₐ[ℚ] F ⊗[ℚ] F :=
  FreeAlgebra.lift ℚ fun i => l i ⊗ₜ[ℚ] (1 : F) + (1 : F) ⊗ₜ[ℚ] l i

lemma Δ_letter (i : Fin 2) : Δ (l i) = l i ⊗ₜ[ℚ] (1 : F) + (1 : F) ⊗ₜ[ℚ] l i :=
  FreeAlgebra.lift_ι_apply _ _

/-- The series `g = e^X e^Y`. -/
def g : F⟦X⟧ := E (l 0) * E (l 1)

/-- The part `Z_n` of degree `n` of `Z = ln(e^X e^Y)`. -/
def Z (n : ℕ) : F := coeff n (Lg g)

lemma g_zero : coeff 0 g = 1 := by simp [g, coeff_mul, E_zero]

/-- Step 1. `Δ(Z_n) = Z_n ⊗ 1 + 1 ⊗ Z_n`. -/
theorem doubled (n : ℕ) : Δ (Z n) = Z n ⊗ₜ[ℚ] (1 : F) + (1 : F) ⊗ₜ[ℚ] Z n := by
  let L : F →ₐ[ℚ] F ⊗[ℚ] F := Algebra.TensorProduct.includeLeft
  let Q : F →ₐ[ℚ] F ⊗[ℚ] F := Algebra.TensorProduct.includeRight
  have com (a b : F) : Commute (L a) (Q b) := by
    change (a ⊗ₜ[ℚ] (1 : F)) * ((1 : F) ⊗ₜ[ℚ] b) = ((1 : F) ⊗ₜ[ℚ] b) * (a ⊗ₜ[ℚ] (1 : F))
    simp
  have coms (u v : F⟦X⟧) : Commute (map (L : F →+* F ⊗[ℚ] F) u) (map (Q : F →+* F ⊗[ℚ] F) v) :=
    comm_series fun m n => by rw [coeff_map, coeff_map]; exact com _ _
  -- `Δ(e^x) = e^x ⊗ e^x` for a letter `x`
  have letter (i : Fin 2) : map (Δ : F →+* F ⊗[ℚ] F) (E (l i)) =
      map (L : F →+* F ⊗[ℚ] F) (E (l i)) * map (Q : F →+* F ⊗[ℚ] F) (E (l i)) := by
    rw [map_E, map_E, map_E, Δ_letter, ← E_add (com _ _)]
    rfl
  -- `Δ(g) = (g ⊗ 1)(1 ⊗ g)`
  have split : map (Δ : F →+* F ⊗[ℚ] F) g =
      map (L : F →+* F ⊗[ℚ] F) g * map (Q : F →+* F ⊗[ℚ] F) g := by
    rw [g, map_mul, map_mul, map_mul, letter, letter, mul_assoc, mul_assoc,
      ← mul_assoc (map (Q : F →+* F ⊗[ℚ] F) (E (l 0))), ← (coms (E (l 1)) (E (l 0))).eq, mul_assoc]
  have key : map (Δ : F →+* F ⊗[ℚ] F) (Lg g) =
      map (L : F →+* F ⊗[ℚ] F) (Lg g) + map (Q : F →+* F ⊗[ℚ] F) (Lg g) := by
    rw [map_Lg, split, Lg_mul (coms g g) (by rw [coeff_map, g_zero, map_one])
      (by rw [coeff_map, g_zero, map_one]), map_Lg, map_Lg]
  have := congrArg (coeff n) key
  rw [map_add, coeff_map, coeff_map, coeff_map] at this
  exact this

/-- The product of the letters of a word. -/
def word (w : List (Fin 2)) : F := (w.map l).prod

/-- The repeated commutator `[x₁,[x₂,…,[x_{n-1},x_n]…]]` of the letters of a word. -/
def nested : List (Fin 2) → F
  | [] => 0
  | [i] => l i
  | i :: j :: w => l i * nested (j :: w) - nested (j :: w) * l i

/-- The words form a basis of the free algebra. -/
def words : Module.Basis (List (Fin 2)) ℚ F := 
  (FreeAlgebra.basisFreeMonoid ℚ (Fin 2)).reindex
    ⟨FreeMonoid.toList, FreeMonoid.ofList, fun _ => rfl, fun _ => rfl⟩

lemma words_apply (w : List (Fin 2)) : words w = word w := by
  have h : FreeAlgebra.basisFreeMonoid ℚ (Fin 2) (FreeMonoid.ofList w) = word w := by
    simp [FreeAlgebra.basisFreeMonoid, FreeAlgebra.equivMonoidAlgebraFreeMonoid, word,
      FreeMonoid.lift_apply]
  exact (Module.Basis.reindex_apply _ _ _).trans h

/-- The operator that makes commutators. -/
def D : F →ₗ[ℚ] F := words.constr ℚ nested

lemma D_word (w : List (Fin 2)) : D (word w) = nested w := by
  rw [← words_apply, D, Module.Basis.constr_basis]

/-- The coefficient of the empty word. -/
def ε : F →ₐ[ℚ] ℚ := FreeAlgebra.lift ℚ fun _ => 0

lemma ε_word (i : Fin 2) (w : List (Fin 2)) : ε (word (i :: w)) = 0 := by
  simp [word, ε, l]

lemma ε_nil : ε (word []) = 1 := by simp [word]

/-- For a word `a` with at least one letter `D(xa) = [x, D(a)]`, and `D(x) = x`. -/
lemma D_cons (i : Fin 2) (a : F) : D (l i * a) = l i * D a - D a * l i + ε a • l i := by
  have : D.comp (LinearMap.mulLeft ℚ (l i)) = (LinearMap.mulLeft ℚ (l i)).comp D
      - (LinearMap.mulRight ℚ (l i)).comp D + ε.toLinearMap.smulRight (l i) := by
    refine words.ext fun w => ?_
    rw [words_apply]
    change D (l i * word w) = l i * D (word w) - D (word w) * l i + ε (word w) • l i
    have c : l i * word w = word (i :: w) := by simp [word]
    rw [c, D_word, D_word]
    cases w with
    | nil => simp [nested, ε_nil]
    | cons j w => rw [ε_word, zero_smul, add_zero]; rfl
  exact LinearMap.congr_fun this a

/-- The map `a ⊗ b ↦ D(a) b`. -/
def Φ : F ⊗[ℚ] F →ₗ[ℚ] F := (LinearMap.mul' ℚ F).comp (D.rTensor F)

lemma Φ_tmul (a b : F) : Φ (a ⊗ₜ[ℚ] b) = D a * b := by simp [Φ]

/-- The map `a ⊗ b ↦ ε(a) b`. -/
def ηmap : F ⊗[ℚ] F →ₐ[ℚ] F :=
  (Algebra.TensorProduct.lid ℚ F).toAlgHom.comp (Algebra.TensorProduct.map ε (AlgHom.id ℚ F))

lemma η_tmul (a b : F) : ηmap (a ⊗ₜ[ℚ] b) = ε a • b := by simp [ηmap]

/-- The term of `Δ(a)` with the first factor `1` is `1 ⊗ a`. -/
lemma η_Δ (a : F) : ηmap (Δ a) = a := by
  have : ηmap.comp Δ = AlgHom.id ℚ F := by
    refine FreeAlgebra.hom_ext (funext fun i => ?_)
    change ηmap (Δ (l i)) = l i
    rw [Δ_letter, map_add, η_tmul, η_tmul]
    simp [ε, l]
  exact DFunLike.congr_fun this a

/-- The computation of step 2 for one new letter. -/
lemma Φ_step (i : Fin 2) (u : F ⊗[ℚ] F) :
    Φ ((l i ⊗ₜ[ℚ] (1 : F) + (1 : F) ⊗ₜ[ℚ] l i) * u) = l i * ηmap u + l i * Φ u := by
  induction u with
  | add u v hu hv => rw [mul_add, map_add, hu, hv, map_add, map_add]; noncomm_ring
  | tmul a b =>
    rw [add_mul, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, one_mul, map_add, Φ_tmul, Φ_tmul, Φ_tmul, η_tmul, D_cons, add_mul, smul_mul_assoc,
      mul_smul_comm]
    noncomm_ring

/-- Step 2. If `Δ(a) = ∑ a' ⊗ a''` for a word `a` of length `n`, then `∑ D(a') a'' = n a`. -/
theorem operator (w : List (Fin 2)) : Φ (Δ (word w)) = (w.length : ℚ) • word w := by
  induction w with
  | nil =>
    have d1 : D 1 = 0 := by simpa [word, nested] using D_word []
    have : Δ (word []) = (1 : F) ⊗ₜ[ℚ] (1 : F) := by simp [word, Algebra.TensorProduct.one_def]
    rw [this, Φ_tmul, d1]
    simp
  | cons i w ih =>
    have c : word (i :: w) = l i * word w := by simp [word]
    rw [c, map_mul, Δ_letter, Φ_step, η_Δ, ih, mul_smul_comm, List.length_cons]
    push_cast
    rw [add_smul, one_smul, add_comm]

/-- The polynomials that are combinations of words of length `n`. -/
def W (n : ℕ) : Submodule ℚ F := Submodule.span ℚ (word '' {w | w.length = n})

lemma operator_W {n : ℕ} {a : F} (ha : a ∈ W n) : Φ (Δ a) = (n : ℚ) • a := by
  induction ha using Submodule.span_induction with
  | mem a h => obtain ⟨w, rfl, rfl⟩ := h; exact operator w
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb, smul_add]
  | smul c a _ ha => rw [map_smul, map_smul, ha, smul_comm]

lemma W_mul {m n : ℕ} {a b : F} (ha : a ∈ W m) (hb : b ∈ W n) : a * b ∈ W (m + n) := by
  have : a * b ∈ W m * W n := Submodule.mul_mem_mul ha hb
  rw [W, W, Submodule.span_mul_span] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
  exact ⟨u ++ v, by simp_all, by simp [word]⟩

lemma one_W : (1 : F) ∈ W 0 := Submodule.subset_span ⟨[], rfl, by simp [word]⟩
lemma letter_W (i : Fin 2) : l i ∈ W 1 := Submodule.subset_span ⟨[i], rfl, by simp [word]⟩

lemma pow_W (i : Fin 2) (n : ℕ) : l i ^ n ∈ W n := by
  induction n with
  | zero => simpa using one_W
  | succ n ih => rw [pow_succ]; exact W_mul ih (letter_W i)

/-- Series whose coefficient of `T^n` is a combination of words of length `n`. -/
def Graded (f : F⟦X⟧) : Prop := ∀ n, coeff n f ∈ W n

lemma Graded.mul {f h : F⟦X⟧} (hf : Graded f) (hh : Graded h) : Graded (f * h) := fun n => by
  rw [coeff_mul]
  refine Submodule.sum_mem _ fun p hp => ?_
  rw [← mem_antidiagonal.mp hp]
  exact W_mul (hf _) (hh _)

lemma graded_one : Graded 1 := fun n => by
  rw [coeff_one]
  split_ifs with h
  · rw [h]; exact one_W
  · exact zero_mem _

lemma graded_g : Graded g := by
  have e (i : Fin 2) : Graded (E (l i)) := fun n => by
    rw [E, coeff_mk]; exact Submodule.smul_mem _ _ (pow_W i n)
  exact (e 0).mul (e 1)

lemma Z_W (n : ℕ) : Z n ∈ W n := by
  have p (k : ℕ) : Graded ((g - 1) ^ k) := by
    induction k with
    | zero => rw [pow_zero]; exact graded_one
    | succ k ih =>
      rw [pow_succ]
      exact ih.mul fun n => by rw [map_sub]; exact sub_mem (graded_g n) (graded_one n)
  rw [Z, Lg, coeff_mk]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (p k n)

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The Lie polynomials: combinations of the letters and of repeated commutators. -/
def LiePoly : LieSubalgebra ℚ F := LieSubalgebra.lieSpan ℚ F {l 0, l 1}

lemma letter_Lie (i : Fin 2) : l i ∈ LiePoly :=
  LieSubalgebra.subset_lieSpan (by fin_cases i <;> simp)

lemma nested_Lie (w : List (Fin 2)) : nested w ∈ LiePoly := by
  induction w with
  | nil => exact zero_mem _
  | cons i w ih =>
    cases w with
    | nil => exact letter_Lie i
    | cons j w => exact LiePoly.lie_mem (letter_Lie i) ih

lemma D_Lie (a : F) : D a ∈ LiePoly := by
  have : a ∈ Submodule.span ℚ (Set.range words) := by rw [words.span_eq]; trivial
  induction this using Submodule.span_induction with
  | mem a h => obtain ⟨w, rfl⟩ := h; rw [words_apply, D_word]; exact nested_Lie w
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a _ ha => rw [map_smul]; exact LiePoly.smul_mem c ha

/-- Step 3. `D(Z_n) = n Z_n`. -/
theorem eigen (n : ℕ) : D (Z n) = (n : ℚ) • Z n := by
  have d1 : D 1 = 0 := by simpa [word, nested] using D_word []
  rw [← operator_W (Z_W n), doubled, map_add, Φ_tmul, Φ_tmul, d1, zero_mul, mul_one, add_zero]

lemma Z_zero : Z 0 = 0 := by simp [Z, Lg]

/-- Step 3. Every `Z_n` is a Lie polynomial. -/
theorem lie (n : ℕ) : Z n ∈ LiePoly := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Z_zero]; exact zero_mem _
  · have : Z n = (n : ℚ)⁻¹ • D (Z n) := by
      rw [eigen, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    rw [this]
    exact LiePoly.smul_mem _ (D_Lie _)

/-- The parts of low degree of `e^X e^Y`. -/
lemma g_low : coeff 1 g = l 0 + l 1 ∧
    coeff 2 g = (1 / 2 : ℚ) • l 0 ^ 2 + l 0 * l 1 + (1 / 2 : ℚ) • l 1 ^ 2 ∧
    coeff 3 g = (1 / 6 : ℚ) • l 0 ^ 3 + (1 / 2 : ℚ) • (l 0 ^ 2 * l 1)
      + (1 / 2 : ℚ) • (l 0 * l 1 ^ 2) + (1 / 6 : ℚ) • l 1 ^ 3 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [g, E, coeff_mul, Nat.antidiagonal_succ, Nat.factorial] <;> abel

/-- Step 3, the first terms. -/
theorem firstTerms : Z 1 = l 0 + l 1 ∧ Z 2 = (1 / 2 : ℚ) • ⁅l 0, l 1⁆ ∧
    Z 3 = (1 / 12 : ℚ) • (⁅l 0, ⁅l 0, l 1⁆⁆ + ⁅l 1, ⁅l 1, l 0⁆⁆) := by
  obtain ⟨g1, g2, g3⟩ := g_low
  have w0 : coeff 0 (g - 1) = 0 := by rw [map_sub, g_zero, coeff_zero_one, sub_self]
  have c0 : constantCoeff g = 1 := by simpa using g_zero
  have w (n : ℕ) (hn : n ≠ 0) : coeff n (g - 1) = coeff n g := by
    rw [map_sub, coeff_one, ite_eq_right hn, sub_zero]
  have p2 : coeff 2 ((g - 1) ^ 2) = coeff 1 g * coeff 1 g := by
    rw [pow_two, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [sum_range_succ, c0]
  have p3 : coeff 3 ((g - 1) ^ 2) = coeff 1 g * coeff 2 g + coeff 2 g * coeff 1 g := by
    rw [pow_two, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [sum_range_succ, c0]
  have p1 : coeff 1 ((g - 1) ^ 2) = 0 := low_zero w0 _ _ (by norm_num)
  have q3 : coeff 3 ((g - 1) ^ 3) = coeff 1 g * coeff 1 g * coeff 1 g := by
    rw [pow_succ _ 2]
    rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [sum_range_succ, c0, p1, p2]
  refine ⟨?_, ?_, ?_⟩
  · simp [Z, Lg, sum_range_succ, w, g1]
  · simp only [Z, Lg, coeff_mk, sum_range_succ, range_zero, sum_empty, pow_one, p2,
      w 2 (by norm_num), g1, g2, pow_zero, LieRing.of_associative_ring_bracket]
    simp only [coeff_one, pow_two, mul_add, add_mul]
    norm_num
    module
  · simp only [Z, Lg, coeff_mk, sum_range_succ, range_zero, sum_empty, pow_one, p3, q3,
      w 3 (by norm_num), g1, g2, g3, pow_zero, LieRing.of_associative_ring_bracket]
    simp only [coeff_one, pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_sub, sub_mul,
      smul_mul_assoc, mul_smul_comm, mul_assoc]
    norm_num
    module

/-! ### Convergence -/

section Convergence
variable {R : Type*} [NormedRing R] [NormedAlgebra ℚ R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- The parts of the series have norms with a sum of at most `r`. -/
def Small (f : R⟦X⟧) (r : ℝ) : Prop :=
  Summable (fun n => ‖coeff n f‖) ∧ ∑' n, ‖coeff n f‖ ≤ r

/-- The sum of all parts of a series. -/
def val (f : R⟦X⟧) : R := ∑' n, coeff n f

omit [NormedAlgebra ℚ R] [NormedAlgebra ℝ R] [CompleteSpace R] in
lemma Small.add {f h : R⟦X⟧} {r s : ℝ} (hf : Small f r) (hh : Small h s) : Small (f + h) (r + s) := by
  have le (n : ℕ) : ‖coeff n (f + h)‖ ≤ ‖coeff n f‖ + ‖coeff n h‖ := by
    rw [map_add]; exact norm_add_le _ _
  have sm := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) le (hf.1.add hh.1)
  refine ⟨sm, (sm.tsum_le_tsum le (hf.1.add hh.1)).trans ?_⟩
  rw [hf.1.tsum_add hh.1]
  exact add_le_add hf.2 hh.2

omit [NormedAlgebra ℚ R] [NormedAlgebra ℝ R] [CompleteSpace R] in
lemma Small.nonneg {f : R⟦X⟧} {r : ℝ} (hf : Small f r) : 0 ≤ r :=
  (tsum_nonneg fun _ => norm_nonneg _).trans hf.2

omit [NormedAlgebra ℚ R] [NormedAlgebra ℝ R] in
lemma Small.mul {f h : R⟦X⟧} {r s : ℝ} (hf : Small f r) (hh : Small h s) :
    Small (f * h) (r * s) ∧ val (f * h) = val f * val h := by
  have le (n : ℕ) : ‖coeff n (f * h)‖ ≤
      ∑ p ∈ antidiagonal n, ‖coeff p.1 f‖ * ‖coeff p.2 h‖ := by
    rw [coeff_mul]
    exact norm_sum_le_of_le _ fun p _ => norm_mul_le _ _
  have maj := summable_sum_mul_antidiagonal_of_summable_mul (f := fun n => ‖coeff n f‖)
    (g := fun n => ‖coeff n h‖) (hf.1.mul_of_nonneg hh.1 (fun _ => norm_nonneg _)
      fun _ => norm_nonneg _)
  have sm := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) le maj
  refine ⟨⟨sm, (sm.tsum_le_tsum le maj).trans ?_⟩, ?_⟩
  · rw [← hf.1.tsum_mul_tsum_eq_tsum_sum_antidiagonal hh.1
      (hf.1.mul_of_nonneg hh.1 (fun _ => norm_nonneg _) fun _ => norm_nonneg _)]
    exact mul_le_mul hf.2 hh.2 (tsum_nonneg fun _ => norm_nonneg _) hf.nonneg
  · rw [val, val, val, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf.1 hh.1]
    simp only [coeff_mul]

omit [NormedAlgebra ℚ R] [NormedAlgebra ℝ R] in
lemma Small.pow {f : R⟦X⟧} {r : ℝ} (hf : Small f r) (k : ℕ) :
    Small (f ^ (k + 1)) (r ^ (k + 1)) ∧ val (f ^ (k + 1)) = val f ^ (k + 1) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    rw [pow_succ f, pow_succ r, pow_succ (val f), ← ih.2]
    exact ih.1.mul hf

omit [NormedAlgebra ℝ R] in
/-- The letters replaced by matrices: the words of `e^X - 1` have norms with a sum of at most
`e^‖X‖ - 1`. -/
lemma small_E (x : R) : Small (E x - 1) (Real.exp ‖x‖ - 1) ∧ val (E x - 1) = NormedSpace.exp x - 1 := by
  have one : HasSum (fun n => coeff n (1 : R⟦X⟧)) 1 := by
    simp only [coeff_one]; exact hasSum_ite_eq 0 1
  have main : HasSum (fun n => coeff n (E x - 1)) (NormedSpace.exp x - 1) := by
    simp only [map_sub, E, coeff_mk]
    exact (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) x).sub one
  have maj : HasSum (fun n : ℕ => ‖x‖ ^ n / Nat.factorial n - if n = 0 then 1 else 0) (Real.exp ‖x‖ - 1) := by
    refine HasSum.sub ?_ (hasSum_ite_eq 0 1)
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ‖x‖
  have le (n : ℕ) : ‖coeff n (E x - 1)‖ ≤ ‖x‖ ^ n / Nat.factorial n - if n = 0 then 1 else 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [map_sub, E_zero, coeff_zero_one]; simp
    · rw [map_sub, coeff_one, ite_eq_right hn.ne', ite_eq_right hn.ne', sub_zero, sub_zero, E,
        coeff_mk, norm_smul, div_eq_inv_mul]
      gcongr
      · rw [← Rat.norm_cast_real, Rat.cast_inv, Rat.cast_natCast, norm_inv, Real.norm_natCast]
      · exact norm_pow_le' x hn
  have sm := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) le maj.summable
  exact ⟨⟨sm, (sm.tsum_le_tsum le maj.summable).trans maj.tsum_eq.le⟩, main.tsum_eq⟩

omit [NormedAlgebra ℝ R] in
lemma small_g (x y : R) : Small (E x * E y - 1) (Real.exp (‖x‖ + ‖y‖) - 1) ∧
    val (E x * E y - 1) = NormedSpace.exp x * NormedSpace.exp y - 1 := by
  obtain ⟨sx, vx⟩ := small_E x
  obtain ⟨sy, vy⟩ := small_E y
  obtain ⟨sp, vp⟩ := sx.mul sy
  have e : E x * E y - 1 = (E x - 1) * (E y - 1) + (E x - 1) + (E y - 1) := by noncomm_ring
  have s2 := (sp.add sx).add sy
  constructor
  · rw [e, Real.exp_add]
    convert s2 using 1
    ring
  · have a : val ((E x - 1) * (E y - 1) + (E x - 1) + (E y - 1)) =
        val ((E x - 1) * (E y - 1)) + val (E x - 1) + val (E y - 1) := by
      simp only [val, map_add]
      rw [(sp.1.of_norm.add sx.1.of_norm).tsum_add sy.1.of_norm,
        sp.1.of_norm.tsum_add sx.1.of_norm]
    rw [e, a, vp, vx, vy]
    noncomm_ring

omit [NormedAlgebra ℚ R] [NormedAlgebra ℝ R] [CompleteSpace R] in
lemma comm_tsum {a : R} {f : ℕ → R} (hf : Summable f) (h : ∀ n, Commute a (f n)) :
    Commute a (∑' n, f n) := by
  refine (hf.hasSum.mul_left a).unique ?_
  simp only [fun n => (h n).eq]
  exact hf.hasSum.mul_right a

/-- The coefficients of the logarithm. -/
def lc (k : ℕ) : ℚ := (-1) ^ (k + 1) / k

omit [NormedAlgebra ℚ R] in
/-- The identity `e^{ln(1+u)} = 1 + u` for `‖u‖ < 1`, by differentiation along the line `s u`. -/
theorem exp_log {u : R} (hu : ‖u‖ < 1) :
    NormedSpace.exp (∑' k : ℕ, (lc k : ℝ) • u ^ k) = 1 + u := by
  have ru := norm_nonneg u
  obtain ⟨ρ, h1, h2⟩ : ∃ ρ : ℝ, 1 < ρ ∧ ρ * ‖u‖ < 1 := by
    refine ⟨2 / (1 + ‖u‖), by rw [lt_div_iff₀ (by positivity)]; linarith, ?_⟩
    rw [div_mul_eq_mul_div, div_lt_one (by positivity)]; linarith
  let t : Set ℝ := Metric.ball 0 ρ
  let G : ℕ → ℝ → R := fun k s => ((lc k : ℝ) * s ^ k) • u ^ k
  let G' : ℕ → ℝ → R := fun k s => ((lc k : ℝ) * (k * s ^ (k - 1))) • u ^ k
  have dG (k : ℕ) (s : ℝ) : HasDerivAt (G k) (G' k s) s :=
    ((hasDerivAt_pow k s).const_mul (lc k : ℝ)).smul_const _
  have G'zero (s : ℝ) : G' 0 s = 0 := by simp [G', lc]
  have G'succ (k : ℕ) (s : ℝ) : G' (k + 1) s = (-(s • u)) ^ k * u := by
    have a : (lc (k + 1) : ℝ) * (((k + 1 : ℕ) : ℝ) * s ^ (k + 1 - 1)) = (-s) ^ k := by
      have np : (-s) ^ k = (-1) ^ k * s ^ k := neg_pow s k
      rw [lc, np]; push_cast; field_simp; rw [pow_add]; ring
    change ((lc (k + 1) : ℝ) * (((k + 1 : ℕ) : ℝ) * s ^ (k + 1 - 1))) • u ^ (k + 1) = _
    rw [a, ← neg_smul, smul_pow, pow_succ, smul_mul_assoc]
  have qn (s : ℝ) (hs : s ∈ t) : ‖-(s • u)‖ ≤ ρ * ‖u‖ := by
    rw [norm_neg, norm_smul]
    gcongr
    exact (mem_ball_zero_iff.mp hs).le
  have bound (k : ℕ) (s : ℝ) (hs : s ∈ t) : ‖G' k s‖ ≤ (ρ * ‖u‖) ^ (k - 1) := by
    rcases k with _ | k
    · rw [G'zero]; simp
    · rw [G'succ, Nat.add_sub_cancel]
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simpa using hu.le
      · calc _ ≤ ‖(-(s • u)) ^ k‖ * ‖u‖ := norm_mul_le _ _
          _ ≤ (ρ * ‖u‖) ^ k * 1 := by
            gcongr
            exact (norm_pow_le' _ hk).trans (pow_le_pow_left₀ (norm_nonneg _) (qn s hs) _)
          _ = _ := mul_one _
  have sumB : Summable fun k : ℕ => (ρ * ‖u‖) ^ (k - 1) :=
    (summable_nat_add_iff 1).mp (by
      simpa using summable_geometric_of_lt_one (by positivity) h2)
  have zt : (0 : ℝ) ∈ t := Metric.mem_ball_self (by linarith)
  have sum0 : Summable fun k => G k 0 := by
    refine summable_of_ne_finset_zero (s := {0}) fun k hk => ?_
    have : k ≠ 0 := by simpa using hk
    simp [G, this]
  let ℓ : ℝ → R := fun s => ∑' k, G k s
  let V : ℝ → R := fun s => ∑' k, G' k s
  have dℓ (s : ℝ) (hs : s ∈ t) : HasDerivAt ℓ (V s) s :=
    hasDerivAt_tsum_of_isPreconnected sumB Metric.isOpen_ball
      (convex_ball (0 : ℝ) ρ).isPreconnected (fun k s _ => dG k s) bound zt sum0 hs
  have sumG (s : ℝ) (hs : s ∈ t) : Summable fun k => G k s :=
    summable_of_summable_hasDerivAt_of_isPreconnected sumB Metric.isOpen_ball
      (convex_ball (0 : ℝ) ρ).isPreconnected (fun k s _ => dG k s) bound zt sum0 hs
  have sumG' (s : ℝ) (hs : s ∈ t) : Summable fun k => G' k s :=
    Summable.of_norm_bounded sumB fun k => bound k s hs
  -- the derivative of the logarithm is `u (1 + s u)⁻¹`
  have Vu (s : ℝ) (hs : s ∈ t) : (1 + s • u) * V s = u := by
    have q1 : ‖-(s • u)‖ < 1 := (qn s hs).trans_lt h2
    have geo : Summable fun k : ℕ => (-(s • u)) ^ k := summable_geometric_of_norm_lt_one q1
    have : V s = (∑' k : ℕ, (-(s • u)) ^ k) * u := by
      change ∑' k, G' k s = _
      rw [(sumG' s hs).tsum_eq_zero_add, G'zero, zero_add, ← geo.tsum_mul_right]
      simp only [G'succ]
    rw [this, ← mul_assoc]
    have g := mul_neg_geom_series (-(s • u)) q1
    rw [sub_neg_eq_add] at g
    rw [g, one_mul]
  have cu (s : ℝ) (hs : s ∈ t) : Commute u (V s) :=
    comm_tsum (sumG' s hs) fun k => ((Commute.refl u).pow_right k).smul_right _
  have cℓ (s : ℝ) (hs : s ∈ t) : Commute (V s) (ℓ s) :=
    comm_tsum (sumG s hs) fun k => ((cu s hs).symm.pow_right k).smul_right _
  let P : ℝ → R := fun s => NormedSpace.exp (-ℓ s) * (1 + s • u)
  have dP (s : ℝ) (hs : s ∈ t) : HasDerivAt P 0 s := by
    have fd := (Derivative.smoothExp (R := R)).differentiable (by simp) (-ℓ s)
    have de := fd.hasFDerivAt.comp_hasDerivAt s (dℓ s hs).neg
    have val : fderiv ℝ NormedSpace.exp (-ℓ s) (-V s) = NormedSpace.exp (-ℓ s) * -V s := by
      have ad0 : Derivative.adL (-ℓ s) (-V s) = 0 := by
        rw [Derivative.adL_apply, neg_mul_neg, neg_mul_neg, (cℓ s hs).eq, sub_self]
      have h := Derivative.direction (-ℓ s) (-V s)
      have h' := h.unique (hasSum_single 0 fun k hk => by
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
        rw [Nat.succ_eq_add_one, pow_succ]
        change _ • (Derivative.adL (-ℓ s) ^ j) (Derivative.adL (-ℓ s) (-V s)) = 0
        rw [ad0, map_zero, smul_zero])
      have c0 : Derivative.c 0 • (Derivative.adL (-ℓ s) ^ 0) (-V s) = -V s := by
        simp [Derivative.c]
      rw [c0] at h'
      calc _ = NormedSpace.exp (-ℓ s) * (NormedSpace.exp (- -ℓ s) *
            fderiv ℝ NormedSpace.exp (-ℓ s) (-V s)) := by
            rw [← mul_assoc, (Derivative.inv_exp _).1, one_mul]
        _ = _ := by rw [h']
    rw [val] at de
    have dl : HasDerivAt (fun s : ℝ => 1 + s • u) u s := by
      simpa using ((hasDerivAt_id s).smul_const u).const_add 1
    refine (de.mul dl).congr_deriv ?_
    have c1 : V s * (1 + s • u) = u := by
      rw [← ((Commute.one_left (V s)).add_left ((cu s hs).smul_left s)).eq, Vu s hs]
    change NormedSpace.exp (-ℓ s) * -V s * (1 + s • u) + NormedSpace.exp (-ℓ s) * u = 0
    rw [mul_assoc, neg_mul, c1, mul_neg, neg_add_cancel]
  have inT {s : ℝ} (h0 : 0 ≤ s) (h : s ≤ 1) : s ∈ t := by
    rw [mem_ball_zero_iff, Real.norm_of_nonneg h0]; linarith
  have const := constant_of_has_deriv_right_zero (f := P) (a := 0) (b := 1)
    (fun s hs => (dP s (inT hs.1 hs.2)).continuousAt.continuousWithinAt)
    (fun s hs => (dP s (inT hs.1 hs.2.le)).hasDerivWithinAt) 1 ⟨zero_le_one, le_rfl⟩
  have ℓ0 : ℓ 0 = 0 := by
    refine (tsum_congr fun k => ?_).trans tsum_zero
    rcases k with _ | k <;> simp [G, lc]
  have ℓ1 : ℓ 1 = ∑' k : ℕ, (lc k : ℝ) • u ^ k := tsum_congr fun k => by simp [G]
  have e : NormedSpace.exp (-ℓ 1) * (1 + u) = 1 := by
    have : P 0 = 1 := by simp [P, ℓ0]
    rw [this] at const
    simpa [P] using const
  rw [← ℓ1]
  calc _ = NormedSpace.exp (ℓ 1) * (NormedSpace.exp (-ℓ 1) * (1 + u)) := by rw [e, mul_one]
    _ = _ := by rw [← mul_assoc, (Derivative.inv_exp _).1, one_mul]

/-- The value of a polynomial at two elements of an algebra. -/
def ev (x y : R) : F →ₐ[ℚ] R := FreeAlgebra.lift ℚ ![x, y]

/-- Step 4, part (b), in a real Banach algebra. -/
theorem converges (x y : R) (h : ‖x‖ + ‖y‖ < Real.log 2) :
    Summable (fun n => ‖ev x y (Z n)‖) ∧
    NormedSpace.exp (∑' n, ev x y (Z n)) = NormedSpace.exp x * NormedSpace.exp y := by
  set w : R⟦X⟧ := E x * E y - 1 with hw
  set r := Real.exp (‖x‖ + ‖y‖) - 1 with hr
  obtain ⟨sw, vw⟩ := small_g x y
  have r1 : r < 1 := by
    have : Real.exp (‖x‖ + ‖y‖) < 2 := by
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]; exact Real.exp_lt_exp.mpr h
    linarith
  have r0 : 0 ≤ r := sw.nonneg
  have w0 : coeff 0 w = 0 := by
    rw [hw, map_sub, coeff_zero_one]; simp [coeff_mul, E_zero]
  let a : ℕ → ℕ → R := fun k n => lc k • coeff n (w ^ k)
  -- the part `Z_n` at the matrices is a finite sum of terms of the double series
  have fin (n : ℕ) : HasSum (fun k => a k n) (ev x y (Z n)) := by
    have e : ev x y (Z n) = ∑ k ∈ range (n + 1), a k n := by
      have m : map (ev x y : F →+* R) g = E x * E y := by
        rw [g, map_mul, map_E, map_E]; simp [ev, l]
      have := congrArg (coeff n) (map_Lg (ev x y) g)
      rw [coeff_map, m] at this
      refine Eq.trans this ?_
      rw [Lg, coeff_mk]
      rfl
    rw [e]
    refine hasSum_sum_of_ne_finset_zero fun k hk => ?_
    change lc k • coeff n (w ^ k) = 0
    rw [low_zero w0 _ _ (by simpa using hk), smul_zero]
  -- the double series converges absolutely
  have row (k : ℕ) : Summable (fun n => ‖a k n‖) ∧ ∑' n, ‖a k n‖ ≤ r ^ k := by
    rcases k with _ | k
    · simp [a, lc]
    · obtain ⟨⟨s1, s2⟩, -⟩ := sw.pow k
      have e (n : ℕ) : ‖a (k + 1) n‖ = ‖lc (k + 1)‖ * ‖coeff n (w ^ (k + 1))‖ := norm_smul _ _
      have l1 : ‖lc (k + 1)‖ ≤ 1 := by
        rw [← Rat.norm_cast_real, lc]
        push_cast
        rw [norm_div, norm_pow, norm_neg, norm_one, one_pow]
        refine div_le_one_of_le₀ ?_ (norm_nonneg _)
        rw [Real.norm_of_nonneg (by positivity)]
        linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      simp only [e]
      refine ⟨s1.mul_left _, ?_⟩
      rw [tsum_mul_left]
      calc _ ≤ 1 * r ^ (k + 1) := mul_le_mul l1 s2 (tsum_nonneg fun _ => norm_nonneg _) zero_le_one
        _ = _ := one_mul _
  have dbl : Summable fun p : ℕ × ℕ => ‖a p.1 p.2‖ := by
    refine (summable_prod_of_nonneg fun _ => norm_nonneg _).mpr ⟨fun k => (row k).1, ?_⟩
    exact Summable.of_nonneg_of_le (fun k => tsum_nonneg fun _ => norm_nonneg _)
      (fun k => (row k).2) (summable_geometric_of_lt_one r0 r1)
  have swap : Summable fun p : ℕ × ℕ => ‖a p.2 p.1‖ := dbl.prod_symm
  constructor
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      ((summable_prod_of_nonneg fun _ => norm_nonneg _).mp swap).2
    rw [← (fin n).tsum_eq]
    exact norm_tsum_le_tsum_norm (swap.prod_factor n)
  · -- order the double series by the powers
    have inter : ∑' n, ∑' k, a k n = ∑' k, ∑' n, a k n := by
      have s' : Summable (Function.uncurry a) := dbl.of_norm
      exact s'.tsum_comm
    have order : ∑' n, ev x y (Z n) = ∑' k : ℕ, (lc k : ℝ) • (val w) ^ k := by
      calc _ = ∑' n, ∑' k, a k n := tsum_congr fun n => (fin n).tsum_eq.symm
        _ = ∑' k, ∑' n, a k n := inter
        _ = _ := by
          refine tsum_congr fun k => ?_
          rcases k with _ | k
          · simp [a, lc]
          · obtain ⟨⟨s1, -⟩, v⟩ := sw.pow k
            change ∑' n, lc (k + 1) • coeff n (w ^ (k + 1)) = _
            rw [s1.of_norm.tsum_const_smul, ← v, Rat.cast_smul_eq_qsmul]
            rfl
    have nw : ‖val w‖ < 1 := ((norm_tsum_le_tsum_norm sw.1).trans sw.2).trans_lt r1
    rw [order, exp_log nw, vw]
    abel

end Convergence

open scoped Matrix.Norms.Operator in
/-- grp.lie.bch.proof. Every part `Z_n` of `ln(e^X e^Y)` is a Lie polynomial, the first three are
as stated, and for complex matrices with `‖X‖ + ‖Y‖ < ln 2` the sum of the parts converges
absolutely and has the exponential `e^X e^Y`. -/
theorem bch :
    (∀ n, Z n ∈ LiePoly) ∧
    (Z 1 = l 0 + l 1 ∧ Z 2 = (1 / 2 : ℚ) • ⁅l 0, l 1⁆ ∧
      Z 3 = (1 / 12 : ℚ) • (⁅l 0, ⁅l 0, l 1⁆⁆ + ⁅l 1, ⁅l 1, l 0⁆⁆)) ∧
    ∀ (d : ℕ) (x y : Matrix (Fin d) (Fin d) ℂ), ‖x‖ + ‖y‖ < Real.log 2 →
      Summable (fun n => ‖ev x y (Z n)‖) ∧
      NormedSpace.exp (∑' n, ev x y (Z n)) = NormedSpace.exp x * NormedSpace.exp y :=
  ⟨lie, firstTerms, fun _ x y h => converges x y h⟩

section Euclidean
open scoped Matrix.Norms.L2Operator

/-- The scalars act on matrices entry by entry, also for the norm of the Euclidean operator. -/
local instance scalars (K : Type) [NormedField K] [NormedAlgebra K ℂ] (d : ℕ) :
    NormedAlgebra K (Matrix (Fin d) (Fin d) ℂ) :=
  { (inferInstance : Algebra K (Matrix (Fin d) (Fin d) ℂ)) with
    norm_smul_le := fun r x => by
      have e : r • x = (algebraMap K ℂ r) • x := by
        ext i j; simp [Algebra.smul_def]
      rw [e, norm_smul, norm_algebraMap'] }

/-- Part (b) with the operator norm that belongs to the Euclidean length. -/
theorem euclidean (d : ℕ) (x y : Matrix (Fin d) (Fin d) ℂ) (h : ‖x‖ + ‖y‖ < Real.log 2) :
    Summable (fun n => ‖ev x y (Z n)‖) ∧
    NormedSpace.exp (∑' n, ev x y (Z n)) = NormedSpace.exp x * NormedSpace.exp y :=
  converges x y h

end Euclidean

end Arche.Lessons.LieGroups.Bch
