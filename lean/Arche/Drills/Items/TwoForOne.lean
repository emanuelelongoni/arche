import Arche.Lessons.First.L1Dimension.Examples
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.TwoForOne

/-!
Certificates for the drills of `library/drills/dev.lin.dimension.equal.two-for-one.yaml`.

The dimension of a space of finite dimension is `finrank K V`. The lists of `n` scalars are
`Fin n → K`, with the places counted from `0`, and `degreeLE K n` is the space of the polynomials of
degree at most `n`, with zero.
-/

open Module Function Polynomial

/-! ### Is the second half free? -/

/-- The polynomials of degree at most `3` have the dimension `4`, and it is finite. -/
theorem cubics (K : Type*) [Field K] :
    FiniteDimensional K (degreeLE K 3) ∧ finrank K (degreeLE K 3) = 4 := by
  have e : degreeLE K 3 = degreeLT K 4 := (degreeLT_succ_eq_degreeLE (n := 3)).symm
  rw [e]
  exact ⟨Module.Finite.equiv (degreeLTEquiv K 4).symm, by
    rw [(degreeLTEquiv K 4).finrank_eq, finrank_fin_fun]⟩

/-- Drill `dev.lin.dimension.equal.two-for-one/for-nothing`. Every injective linear map from the triples
to the triples is surjective, and so is every one from the polynomials of degree at most `3` to the lists
of four numbers; these two spaces have the dimension `4`. An injective linear map from the pairs to the
triples is never surjective, since its image has the dimension `2` and not `3`, and there is such a map.
The space of all polynomials does not have finite dimension, and the map `p ↦ x p` on it is linear and
injective and does not reach `1`. -/
theorem for_nothing :
    (∀ T : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ), Injective T → Surjective T) ∧
    ((∀ T : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ), Injective T →
        ¬ Surjective T ∧ finrank ℚ (LinearMap.range T) = 2) ∧
      (∃ T : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ), Injective T) ∧ finrank ℚ (Fin 3 → ℚ) = 3) ∧
    (¬ FiniteDimensional ℚ ℚ[X] ∧
      ∃ T : ℚ[X] →ₗ[ℚ] ℚ[X], (∀ p, T p = X * p) ∧ Injective T ∧ (∀ p, T p ≠ 1) ∧ ¬ Surjective T) ∧
    ((∀ T : degreeLE ℚ 3 →ₗ[ℚ] (Fin 4 → ℚ), Injective T → Surjective T) ∧
      finrank ℚ (degreeLE ℚ 3) = 4 ∧ finrank ℚ (Fin 4 → ℚ) = 4) := by
  obtain ⟨fin, dim⟩ := cubics ℚ
  refine ⟨fun T => LinearMap.injective_iff_surjective.1, ⟨fun T h => ?_, ?_, by simp⟩,
    ⟨Polynomial.not_finite, LinearMap.mulLeft ℚ X, fun _ => rfl, ?_, ?_, ?_⟩,
    fun T => (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [dim])).1, dim, by simp⟩
  · have r : finrank ℚ (LinearMap.range T) = 2 := by
      rw [LinearMap.finrank_range_of_inj h, finrank_fin_fun]
    refine ⟨fun s => ?_, r⟩
    rw [LinearMap.range_eq_top.2 s, finrank_top, finrank_fin_fun] at r
    omega
  · refine ⟨LinearMap.pi ![LinearMap.proj 0, LinearMap.proj 1, 0], fun x y h => ?_⟩
    ext i
    fin_cases i
    · exact congrFun h 0
    · exact congrFun h 1
  · exact fun p q h => mul_left_cancel₀ X_ne_zero h
  · intro p h
    have := congrArg (fun q : ℚ[X] => q.coeff 0) h
    simp at this
  · intro s
    obtain ⟨p, h⟩ := s 1
    have := congrArg (fun q : ℚ[X] => q.coeff 0) h
    simp at this

/-- The polynomial `a + bx + cx²`. -/
noncomputable def quadratic {R : Type*} [CommRing R] (a b c : R) : R[X] := C a + C b * X + C c * X ^ 2

/-- Drill `dev.lin.dimension.equal.two-for-one/p-plus-derivative`. Over every commutative ring, and so for
rational and for real coefficients, `p = a + bx + cx²` satisfies `p + p' = x²` if and only if `a = 2`,
`b = -2` and `c = 1`. The formula of the explanation for `p + p'` is proved, and also that there is no other
solution among all polynomials, of whatever degree. -/
theorem p_plus_derivative (R : Type*) [CommRing R] :
    (∀ a b c : R, quadratic a b c + derivative (quadratic a b c) = X ^ 2 ↔
      a = 2 ∧ b = -2 ∧ c = 1) ∧
    (∀ a b c : R, quadratic a b c + derivative (quadratic a b c) =
      quadratic (a + b) (b + 2 * c) c) ∧
    (∀ p : R[X], p + derivative p = X ^ 2 ↔ p = quadratic 2 (-2) 1) := by
  have formula : ∀ a b c : R, quadratic a b c + derivative (quadratic a b c) =
      quadratic (a + b) (b + 2 * c) c := by
    intro a b c
    simp only [quadratic, derivative_add, derivative_mul, derivative_C, derivative_X, derivative_X_pow,
      C_add, C_mul, C_ofNat, Nat.cast_ofNat]
    ring
  have sol : quadratic (2 : R) (-2) 1 + derivative (quadratic (2 : R) (-2) 1) = X ^ 2 := by
    rw [formula]
    simp [quadratic]
  refine ⟨fun a b c => ⟨fun h => ?_, ?_⟩, formula, fun p => ⟨fun h => ?_, ?_⟩⟩
  · rw [formula] at h
    have h0 := congrArg (fun q : R[X] => q.coeff 0) h
    have h1 := congrArg (fun q : R[X] => q.coeff 1) h
    have h2 := congrArg (fun q : R[X] => q.coeff 2) h
    simp [quadratic, coeff_X, coeff_C, coeff_X_pow] at h0 h1 h2
    subst h2
    have hb : b = -2 := by linear_combination h1
    exact ⟨by linear_combination h0 - hb, hb, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact sol
  · by_contra hne
    have hd : derivative (p - quadratic 2 (-2) 1) = -(p - quadratic 2 (-2) 1) := by
      rw [derivative_sub]
      linear_combination h - sol
    have := degree_derivative_lt (sub_ne_zero.2 hne)
    rw [hd, degree_neg] at this
    exact lt_irrefl _ this
  · rintro rfl
    exact sol

/-! ### Lost and left -/

/-- The dimension of the kernel of a surjective map. -/
theorem ker_of_onto {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [FiniteDimensional K V] (T : V →ₗ[K] W) (h : Surjective T) :
    finrank K W + finrank K (LinearMap.ker T) = finrank K V := by
  rw [← T.finrank_range_add_finrank_ker, LinearMap.range_eq_top.2 h, finrank_top]

/-- The map `(x₁, …, x₅) ↦ (x₁, x₂, x₃)`. -/
def firstThree (K : Type*) [Field K] : (Fin 5 → K) →ₗ[K] (Fin 3 → K) :=
  LinearMap.funLeft K K ![0, 1, 2]

/-- This map reaches every triple. -/
theorem firstThree_onto (K : Type*) [Field K] : Surjective (firstThree K) :=
  LinearMap.funLeft_surjective_of_injective _ _ _ (by decide)

/-- A space of finite dimension can be mapped onto each space whose dimension is not larger. -/
theorem onto_exists {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [FiniteDimensional K V] [FiniteDimensional K W] (h : finrank K W ≤ finrank K V) :
    ∃ T : V →ₗ[K] W, Surjective T := by
  let e := LinearEquiv.ofFinrankEq V (Fin (finrank K V) → K) (finrank_fin_fun K).symm
  let f := LinearEquiv.ofFinrankEq (Fin (finrank K W) → K) W (finrank_fin_fun K)
  refine ⟨f.toLinearMap ∘ₗ LinearMap.funLeft K K (Fin.castLE h) ∘ₗ e.toLinearMap, ?_⟩
  exact f.surjective.comp ((LinearMap.funLeft_surjective_of_injective K K _
    (Fin.castLE_injective h)).comp e.surjective)

/-- Drill `dev.lin.dimension.equal.two-for-one/two-accounts`. Over every field: the kernel of each linear
map from a space of dimension `7` onto a space of dimension `4` has the dimension `3`, and between any two
such spaces there is such a map. For any spaces of the dimensions `5` and `3`, the least dimension of the
kernel of a linear map from the first to the second is `2`: the image has at most the dimension `3`. The map
`(x₁, …, x₅) ↦ (x₁, x₂, x₃)` has a kernel of dimension `2`. -/
theorem two_accounts :
    (∀ (K V W : Type*) [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W],
      finrank K V = 7 → finrank K W = 4 →
        (∀ T : V →ₗ[K] W, Surjective T →
          finrank K (LinearMap.range T) = 4 ∧ finrank K (LinearMap.ker T) = 3) ∧
        ∃ T : V →ₗ[K] W, Surjective T) ∧
    (∀ (K V W : Type*) [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W],
      finrank K V = 5 → finrank K W = 3 →
        IsLeast {d | ∃ S : V →ₗ[K] W, finrank K (LinearMap.ker S) = d} 2 ∧
        ∀ S : V →ₗ[K] W, finrank K (LinearMap.range S) ≤ 3) ∧
    (∀ (K : Type*) [Field K], (∀ x, firstThree K x = ![x 0, x 1, x 2]) ∧
      finrank K (LinearMap.ker (firstThree K)) = 2) := by
  refine ⟨fun K V W _ _ _ _ _ hV hW => ?_, fun K V W _ _ _ _ _ hV hW => ?_, fun K _ => ⟨fun x => ?_, ?_⟩⟩
  · have := FiniteDimensional.of_finrank_pos (K := K) (V := V) (by omega)
    have := FiniteDimensional.of_finrank_pos (K := K) (V := W) (by omega)
    refine ⟨fun T h => ⟨by rw [LinearMap.range_eq_top.2 h, finrank_top, hW], ?_⟩, onto_exists (by omega)⟩
    have := ker_of_onto T h
    omega
  · have := FiniteDimensional.of_finrank_pos (K := K) (V := V) (by omega)
    have := FiniteDimensional.of_finrank_pos (K := K) (V := W) (by omega)
    have le : ∀ S : V →ₗ[K] W, finrank K (LinearMap.range S) ≤ 3 := fun S =>
      hW ▸ Submodule.finrank_le _
    refine ⟨⟨?_, ?_⟩, le⟩
    · obtain ⟨S, h⟩ := onto_exists (K := K) (V := V) (W := W) (by omega)
      refine ⟨S, ?_⟩
      have := ker_of_onto S h
      omega
    · rintro d ⟨S, rfl⟩
      have := S.finrank_range_add_finrank_ker
      have := le S
      omega
  · ext i
    fin_cases i <;> rfl
  · have := ker_of_onto _ (firstThree_onto K)
    simp only [finrank_fin_fun] at this
    omega

/-- The number `n` is the dimension of a space over `K` with a linear map to itself whose kernel is its
image. -/
def Occurs.{u} (K : Type u) [Field K] (n : ℕ) : Prop :=
  ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module K V) (T : V →ₗ[K] V),
    FiniteDimensional K V ∧ finrank K V = n ∧ LinearMap.ker T = LinearMap.range T

/-- If the kernel is the image, the dimension is twice the dimension of the kernel. -/
theorem even_of_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (T : V →ₗ[K] V) (h : LinearMap.ker T = LinearMap.range T) :
    finrank K V = finrank K (LinearMap.ker T) + finrank K (LinearMap.ker T) := by
  have := T.finrank_range_add_finrank_ker
  rw [← h] at this
  exact this.symm

/-- The map of the explanation has the same kernel and image. -/
theorem half_shift {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    (b : Basis (ι ⊕ ι) K V) (T : V →ₗ[K] V) (hb : ∀ i, T (b (.inl i)) = b (.inr i))
    (hc : ∀ i, T (b (.inr i)) = 0) : LinearMap.ker T = LinearMap.range T := by
  apply le_antisymm
  · intro v hv
    have hT : ∀ w i, b.repr (T w) (.inr i) = b.repr w (.inl i) := by
      intro w i
      have : b.coord (.inr i) ∘ₗ T = b.coord (.inl i) := by
        refine b.ext fun j => ?_
        rcases j with j | j
        · rcases eq_or_ne i j with rfl | h
          · simp [hb]
          · simp [hb, Finsupp.single_eq_of_ne, h]
        · simp [hc]
      exact LinearMap.congr_fun this w
    have h0 : ∀ i, b.repr v (.inl i) = 0 := fun i => by
      rw [← hT, LinearMap.mem_ker.1 hv]
      simp
    rw [← b.linearCombination_repr v, Finsupp.linearCombination_apply]
    refine Submodule.sum_mem _ fun j _ => ?_
    rcases j with j | j
    · simp [h0]
    · exact Submodule.smul_mem _ _ ⟨_, hb j⟩
  · have : T ∘ₗ T = 0 := by
      refine b.ext fun j => ?_
      rcases j with j | j <;> simp [hb, hc]
    exact LinearMap.range_le_ker_iff.2 this

/-- There is a linear map that sends each `bᵢ` to `cᵢ` and each `cᵢ` to `0`. -/
theorem build (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (m : ℕ)
    (b : Basis (Fin m ⊕ Fin m) K V) :
    ∃ T : V →ₗ[K] V, (∀ i, T (b (.inl i)) = b (.inr i)) ∧ ∀ i, T (b (.inr i)) = 0 :=
  ⟨b.constr K (Sum.elim (fun i => b (.inr i)) 0), by simp, by simp⟩

/-- Every even dimension occurs. -/
theorem yes (K : Type*) [Field K] (m : ℕ) : Occurs K (m + m) := by
  obtain ⟨T, h, h'⟩ := build K (Fin m ⊕ Fin m → K) m (Pi.basisFun K _)
  exact ⟨_, _, _, T, inferInstance, by simp, half_shift _ T h h'⟩

/-- Only even dimensions occur. -/
theorem no (K : Type*) [Field K] (n : ℕ) : Occurs K n → Even n := by
  rintro ⟨V, _, _, T, _, rfl, h⟩
  exact ⟨_, even_of_eq T h⟩

/-- Drill `dev.lin.dimension.equal.two-for-one/kernel-is-image`. Over every field the dimensions `2`, `4`
and `10` occur, and `3` and `7` do not. In every space of finite dimension the dimensions of a kernel and an
image that are equal add up to the dimension of the space, and a linear map with the same kernel and image
exists if and only if the dimension is even. The map that sends each `bᵢ` to `cᵢ` and each `cᵢ` to `0`
exists and has this property. -/
theorem kernel_is_image :
    (∀ (K : Type*) [Field K],
      Occurs K 2 ∧ ¬ Occurs K 3 ∧ Occurs K 4 ∧ ¬ Occurs K 7 ∧ Occurs K 10) ∧
    (∀ (K V : Type*) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V],
      (∀ T : V →ₗ[K] V, LinearMap.ker T = LinearMap.range T →
        finrank K (LinearMap.ker T) = finrank K (LinearMap.range T) ∧
        finrank K (LinearMap.ker T) + finrank K (LinearMap.range T) = finrank K V) ∧
      ((∃ T : V →ₗ[K] V, LinearMap.ker T = LinearMap.range T) ↔ Even (finrank K V))) ∧
    (∀ (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (m : ℕ) (b : Basis (Fin m ⊕ Fin m) K V),
      finrank K V = 2 * m ∧
      (∃ T : V →ₗ[K] V, (∀ i, T (b (.inl i)) = b (.inr i)) ∧ ∀ i, T (b (.inr i)) = 0) ∧
      ∀ T : V →ₗ[K] V, (∀ i, T (b (.inl i)) = b (.inr i)) → (∀ i, T (b (.inr i)) = 0) →
        LinearMap.ker T = LinearMap.range T) := by
  refine ⟨fun K _ => ⟨yes K 1, fun h => absurd (no K 3 h) (by decide), yes K 2,
    fun h => absurd (no K 7 h) (by decide), yes K 5⟩, fun K V _ _ _ _ => ⟨fun T h => ?_, ?_, ?_⟩,
    fun K V _ _ _ m b => ⟨?_, build K V m b, half_shift b⟩⟩
  · exact ⟨by rw [h], by rw [add_comm, T.finrank_range_add_finrank_ker]⟩
  · rintro ⟨T, h⟩
    exact ⟨_, even_of_eq T h⟩
  · rintro ⟨m, h⟩
    let b : Basis (Fin m ⊕ Fin m) K V :=
      (finBasisOfFinrankEq K V h).reindex finSumFinEquiv.symm
    obtain ⟨T, h, h'⟩ := build K V m b
    exact ⟨T, half_shift b T h h'⟩
  · rw [finrank_eq_card_basis b, Fintype.card_sum, Fintype.card_fin, two_mul]

/-! ### One number -/

/-- The space of the sequences `a₀, a₁, a₂, …` of rational numbers with `aₙ₊₂ = aₙ₊₁ + aₙ` for all `n`. -/
def Sums : Submodule ℚ (ℕ → ℚ) where
  carrier := {a | ∀ n, a (n + 2) = a (n + 1) + a n}
  zero_mem' := fun n => by simp
  add_mem' := by
    intro a b ha hb n
    simp only [Pi.add_apply, ha n, hb n]
    ring
  smul_mem' := by
    intro r a ha n
    simp only [Pi.smul_apply, ha n, smul_add]

/-- The sequence that begins with two given numbers. -/
def continued (p : ℚ × ℚ) : ℕ → ℚ
  | 0 => p.1
  | 1 => p.2
  | n + 2 => continued p (n + 1) + continued p n

/-- Two such sequences with the same first two entries are equal. -/
theorem decided {a b : ℕ → ℚ} (ha : a ∈ Sums) (hb : b ∈ Sums) (h0 : a 0 = b 0) (h1 : a 1 = b 1) :
    a = b := by
  have : ∀ n, a n = b n ∧ a (n + 1) = b (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨h0, h1⟩
    | succ n ih => exact ⟨ih.2, by rw [ha n, hb n, ih.1, ih.2]⟩
  exact funext fun n => (this n).1

/-- A sequence goes to its first two entries. -/
def firstTwo : Sums ≃ₗ[ℚ] ℚ × ℚ where
  toFun a := (a.1 0, a.1 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := ⟨continued p, fun _ => rfl⟩
  left_inv a := Subtype.ext (decided (fun _ => rfl) a.2 rfl rfl)
  right_inv _ := rfl

/-- Drill `dev.lin.dimension.equal.two-for-one/which-are-isomorphic`. The first and the last pair of spaces
are isomorphic, and the other two are not. The dimensions are `4` and `4`, `2` and `1`, `2` and `3`, `2` and
`2`. For any two numbers there is exactly one sequence of the last space that begins with them. -/
theorem which_are_isomorphic :
    (Nonempty (degreeLE ℚ 3 ≃ₗ[ℚ] Matrix (Fin 2) (Fin 2) ℚ) ∧
      ¬ Nonempty (ℂ ≃ₗ[ℝ] ℝ) ∧
      ¬ Nonempty ((Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ)) ∧
      Nonempty (Sums ≃ₗ[ℚ] ℚ × ℚ)) ∧
    (finrank ℚ (degreeLE ℚ 3) = 4 ∧ finrank ℚ (Matrix (Fin 2) (Fin 2) ℚ) = 4) ∧
    (finrank ℝ ℂ = 2 ∧ finrank ℝ ℝ = 1) ∧
    (finrank ℚ (Fin 2 → ℚ) = 2 ∧ finrank ℚ (Fin 3 → ℚ) = 3) ∧
    (finrank ℚ Sums = 2 ∧ finrank ℚ (ℚ × ℚ) = 2) ∧
    (∀ x y : ℚ, ∃! a : ℕ → ℚ, a ∈ Sums ∧ a 0 = x ∧ a 1 = y) := by
  obtain ⟨_, dim⟩ := cubics ℚ
  have mat : finrank ℚ (Matrix (Fin 2) (Fin 2) ℚ) = 4 := by simp [finrank_matrix]
  have two : finrank ℚ (ℚ × ℚ) = 2 := by simp
  refine ⟨⟨⟨LinearEquiv.ofFinrankEq _ _ (dim.trans mat.symm)⟩, ?_, ?_, ⟨firstTwo⟩⟩, ⟨dim, mat⟩,
    ⟨Complex.finrank_real_complex, finrank_self ℝ⟩, ⟨by simp, by simp⟩,
    ⟨firstTwo.finrank_eq.trans two, two⟩, fun x y => ?_⟩
  · rintro ⟨e⟩
    have := e.finrank_eq
    rw [Complex.finrank_real_complex, finrank_self] at this
    omega
  · rintro ⟨e⟩
    have := e.finrank_eq
    simp at this
  · refine ⟨continued (x, y), ⟨fun _ => rfl, rfl, rfl⟩, ?_⟩
    rintro a ⟨h, h0, h1⟩
    exact decided h (fun _ => rfl) h0 h1

/-- Drill `dev.lin.dimension.equal.two-for-one/how-many-vectors`. Every space of dimension `4` over a field
with `3` elements has `81` vectors, and every space with `32` vectors over a field with `2` elements has the
dimension `5`. In general a space of dimension `n` over a field with `q` elements has `q ^ n` vectors. Such
fields and spaces exist. -/
theorem how_many_vectors :
    (∀ (K V : Type*) [Field K] [AddCommGroup V] [Module K V],
      Nat.card K = 3 → finrank K V = 4 → Nat.card V = 81) ∧
    (∀ (K V : Type*) [Field K] [AddCommGroup V] [Module K V],
      Nat.card K = 2 → Nat.card V = 32 → FiniteDimensional K V ∧ finrank K V = 5) ∧
    (∀ (K V : Type*) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V],
      Nat.card V = Nat.card K ^ finrank K V) ∧
    (∃ (K V : Type) (_ : Field K) (_ : AddCommGroup V) (_ : Module K V),
      Nat.card K = 3 ∧ finrank K V = 4) ∧
    (∃ (K V : Type) (_ : Field K) (_ : AddCommGroup V) (_ : Module K V),
      Nat.card K = 2 ∧ Nat.card V = 32) := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  refine ⟨fun K V _ _ _ hK hV => ?_, fun K V _ _ _ hK hV => ?_, fun K V _ _ _ _ =>
    natCard_eq_pow_finrank, ⟨ZMod 3, Fin 4 → ZMod 3, inferInstance, inferInstance, inferInstance,
      by simp, by simp⟩, ⟨ZMod 2, Fin 5 → ZMod 2, inferInstance, inferInstance, inferInstance,
      by simp, by simp⟩⟩
  · have := FiniteDimensional.of_finrank_pos (K := K) (V := V) (by omega)
    rw [natCard_eq_pow_finrank (K := K), hK, hV]
    norm_num
  · have : Finite V := Nat.finite_of_card_ne_zero (by omega)
    have fin : FiniteDimensional K V := Module.Finite.of_finite
    refine ⟨fin, Nat.pow_right_injective le_rfl ?_⟩
    change 2 ^ finrank K V = 2 ^ 5
    rw [← hK, ← natCard_eq_pow_finrank, hV, hK]

/-! ### From one side only -/

/-- Drill `dev.lin.dimension.equal.two-for-one/one-sided-inverse`. In every space of finite dimension over
any field, `S(T(v)) = v` for all `v` implies `T(S(v)) = v` for all `v`; and `T` is injective, in any
dimension, and surjective, in finite dimension. In infinite dimension this fails over every field: on the
sequences with only finitely many entries different from `0`, let `T` move every entry one place on and put
`0` in front, and let `S` leave out the first entry. -/
theorem one_sided_inverse :
    (∀ (K V : Type*) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (S T : V →ₗ[K] V), (∀ v, S (T v) = v) → Surjective T ∧ ∀ v, T (S v) = v) ∧
    (∀ (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
      (S T : V →ₗ[K] V), (∀ v, S (T v) = v) → Injective T) ∧
    (∀ (K : Type*) [Field K], ¬ FiniteDimensional K (ℕ →₀ K) ∧
      ∃ S T : (ℕ →₀ K) →ₗ[K] (ℕ →₀ K),
        (∀ a, T a 0 = 0 ∧ ∀ n, T a (n + 1) = a n) ∧ (∀ a n, S a n = a (n + 1)) ∧
        (∀ v, S (T v) = v) ∧ ¬ ∀ v, T (S v) = v) := by
  refine ⟨fun K V _ _ _ _ S T h => ?_, fun K V _ _ _ S T h => LeftInverse.injective h,
    fun K _ => ⟨fun h => ?_, ?_⟩⟩
  · have sur : Surjective T := LinearMap.injective_iff_surjective.1 (LeftInverse.injective h)
    refine ⟨sur, fun v => ?_⟩
    obtain ⟨u, rfl⟩ := sur v
    rw [h]
  · obtain ⟨T, _, _, _, inj, _, no, _⟩ := Arche.Lessons.First.L1Dimension.Examples.shifts K
    exact no (LinearMap.injective_iff_surjective.1 inj)
  · obtain ⟨T, S, hT, hS, -, -, -, -, -, -, st, ts, -⟩ :=
      Arche.Lessons.First.L1Dimension.Examples.shifts K
    exact ⟨S, T, hT, hS, LinearMap.congr_fun st, fun h => ts (LinearMap.ext h)⟩

end Arche.Drills.Items.TwoForOne
