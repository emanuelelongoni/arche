import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic

/-! Certificates for the first half of the claims on the page of `lin.coords.basis`. -/

set_option autoImplicit false

open Module

namespace Arche.Drills.Claims.BasisPageA

universe u v w z

/-- Let a linear map `φ` from `V` to lists of scalars be `0` only at `0`, and let `b` be a family on
which it has as values the lists with one `1` and zeros elsewhere. Then `b` is a basis, and `φ` gives the
coordinates. -/
theorem basis_of_coordinates {K : Type u} {V : Type v} {ι : Type w} [Ring K] [AddCommGroup V]
    [Module K V] [Fintype ι] [DecidableEq ι] (φ : V →ₗ[K] (ι → K)) (inj : ∀ x, φ x = 0 → x = 0)
    (b : ι → V) (hb : ∀ i, φ (b i) = Pi.single i 1) :
    ∃ B : Basis ι K V, (∀ i, B i = b i) ∧ ∀ x i, B.repr x i = φ x i := by
  have hi : Function.Injective φ := (injective_iff_map_eq_zero φ).2 inj
  have hs : Function.Surjective φ := fun c => by
    refine ⟨∑ i, c i • b i, ?_⟩
    simp only [map_sum, map_smul, hb]
    exact (pi_eq_sum_univ' c).symm
  refine ⟨Basis.ofEquivFun (LinearEquiv.ofBijective φ ⟨hi, hs⟩), fun i => ?_, fun x i => rfl⟩
  rw [Basis.coe_ofEquivFun, LinearEquiv.symm_apply_eq]
  exact (hb i).symm

/-- `lin.coords.basis#any-number`: let `b₁ ≠ 0`. If `v` is not a multiple of `b₁`, then for every
scalar `a` there is a basis that contains `b₁` and in which `v` has the coordinate `a` at `b₁`. If
`v = c b₁`, its coordinate at `b₁` is `c` in every basis that contains `b₁`. -/
theorem any_number {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    (b₁ : V) (hb : b₁ ≠ 0) (x : V) :
    ((∀ c : K, x ≠ c • b₁) → ∀ a : K, ∃ (ι : Type v) (B : Basis ι K V) (i : ι),
      B i = b₁ ∧ B.repr x i = a) ∧
    (∀ c : K, x = c • b₁ → ∀ (ι : Type w) (B : Basis ι K V) (i : ι),
      B i = b₁ → B.repr x i = c) := by
  refine ⟨fun hx a => ?_, ?_⟩
  · have hne : b₁ ≠ x - a • b₁ := fun h => hx (1 + a) (by
      rw [add_smul, one_smul]; exact (sub_eq_iff_eq_add.1 h.symm))
    have li : LinearIndepOn K id ({b₁, x - a • b₁} : Set V) := by
      rw [LinearIndepOn.pair_iff _ hne]
      intro s t h
      have ht : t = 0 := by
        by_contra ht
        refine hx (a - t⁻¹ * s) ?_
        have h2 : t⁻¹ • (s • b₁ + t • (x - a • b₁)) = 0 := by
          simp only [id] at h; rw [h, smul_zero]
        rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ ht, one_smul] at h2
        rw [sub_smul, ← sub_eq_zero, ← h2]; abel
      subst ht
      simpa [hb] using h
    let B := Basis.extend li
    have mem := li.subset_extend (Set.subset_univ _)
    let i : li.extend (Set.subset_univ _) := ⟨b₁, mem (by simp)⟩
    let j : li.extend (Set.subset_univ _) := ⟨x - a • b₁, mem (by simp)⟩
    have hi : B i = b₁ := Basis.extend_apply_self li i
    have hj : B j = x - a • b₁ := Basis.extend_apply_self li j
    have hij : j ≠ i := fun h => hne (congrArg Subtype.val h).symm
    refine ⟨_, B, i, hi, ?_⟩
    have e : x = a • B i + B j := by rw [hi, hj]; abel
    have e' := DFunLike.congr_fun (congrArg B.repr e) i
    rw [map_add, map_smul, B.repr_self, B.repr_self] at e'
    simpa [Finsupp.single_eq_of_ne hij.symm] using e'
  · rintro c rfl ι B i rfl
    simp

/-- `lin.coords.basis#whole-numbers`: over the whole numbers `2, 3` spans, neither can be left out, and
the family is dependent. `2` alone is independent, cannot be enlarged, and does not span. `1` alone and
`-1` alone are bases, and every basis has exactly one member, which is `1` or `-1`. -/
theorem whole_numbers :
    (Submodule.span ℤ (Set.range ![(2 : ℤ), 3]) = ⊤ ∧
      Submodule.span ℤ (Set.range ![(2 : ℤ)]) ≠ ⊤ ∧
      Submodule.span ℤ (Set.range ![(3 : ℤ)]) ≠ ⊤ ∧
      ¬ LinearIndependent ℤ ![(2 : ℤ), 3]) ∧
    (LinearIndependent ℤ ![(2 : ℤ)] ∧ ∀ m : ℤ, ¬ LinearIndependent ℤ ![(2 : ℤ), m]) ∧
    (∃ B : Basis (Fin 1) ℤ ℤ, ⇑B = ![1]) ∧ (∃ B : Basis (Fin 1) ℤ ℤ, ⇑B = ![-1]) ∧
    ∀ (ι : Type u) (B : Basis ι ℤ ℤ), ∃ i, (∀ j, j = i) ∧ (B i = 1 ∨ B i = -1) := by
  have dep : ∀ m : ℤ, ¬ LinearIndependent ℤ ![(2 : ℤ), m] := fun m h => by
    have := (LinearIndependent.pair_iff.1 h m (-2) (by simp only [smul_eq_mul]; ring)).2
    omega
  have one : ∀ k : ℤ, Submodule.span ℤ (Set.range ![k]) = ⊤ → k ∣ 1 := fun k h => by
    have : (1 : ℤ) ∈ Submodule.span ℤ (Set.range ![k]) := h ▸ Submodule.mem_top
    rw [Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Submodule.mem_span_singleton] at this
    obtain ⟨a, ha⟩ := this
    exact ⟨a, by rw [← ha, smul_eq_mul, mul_comm]⟩
  refine ⟨⟨?_, fun h => ?_, fun h => ?_, dep 3⟩, ⟨?_, dep⟩, ?_, ?_, fun ι B => ?_⟩
  · refine Submodule.eq_top_iff'.2 fun n => ?_
    have h2 : (2 : ℤ) ∈ Submodule.span ℤ (Set.range ![(2 : ℤ), 3]) :=
      Submodule.subset_span ⟨0, rfl⟩
    have h3 : (3 : ℤ) ∈ Submodule.span ℤ (Set.range ![(2 : ℤ), 3]) :=
      Submodule.subset_span ⟨1, rfl⟩
    have := Submodule.sub_mem _ (Submodule.smul_mem _ n h3) (Submodule.smul_mem _ n h2)
    rwa [show n • (3 : ℤ) - n • (2 : ℤ) = n by simp only [smul_eq_mul]; ring] at this
  · have := one 2 h; omega
  · have := one 3 h; omega
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    fin_cases i
    simpa using hg
  · obtain ⟨B, h, -⟩ := basis_of_coordinates (LinearMap.pi fun _ : Fin 1 => (LinearMap.id : ℤ →ₗ[ℤ] ℤ))
      (fun x hx => congrFun hx 0) ![1] (fun i => by ext j; fin_cases i; fin_cases j; simp)
    exact ⟨B, funext h⟩
  · obtain ⟨B, h, -⟩ := basis_of_coordinates (LinearMap.pi fun _ : Fin 1 => (-LinearMap.id : ℤ →ₗ[ℤ] ℤ))
      (fun x hx => by simpa using congrFun hx 0) ![-1]
      (fun i => by ext j; fin_cases i; fin_cases j; simp)
    exact ⟨B, funext h⟩
  · have : Nonempty ι := B.index_nonempty
    obtain ⟨i⟩ := this
    have uniq : ∀ j, j = i := fun j => by
      by_contra hji
      have h : B i • B j = B j • B i := by simp only [smul_eq_mul]; ring
      have := DFunLike.congr_fun (congrArg B.repr h) j
      rw [map_smul, map_smul, B.repr_self, B.repr_self] at this
      simp [Finsupp.single_eq_of_ne hji] at this
      exact B.ne_zero i this
    refine ⟨i, uniq, Int.isUnit_iff.1 (IsUnit.of_mul_eq_one (B.repr 1 i) ?_)⟩
    have h1 : B.repr 1 = Finsupp.single i (B.repr 1 i) := by
      ext j; rw [uniq j]; simp
    have h2 := B.linearCombination_repr 1
    rw [h1, Finsupp.linearCombination_single, smul_eq_mul, mul_comm] at h2
    exact h2

/-- `lin.coords.basis#white`: red, green, blue; yellow, green, blue; and yellow, green, cyan are bases
of `ℝ³`, in which white has the coordinates `1, 1, 1` and `1, 0, 1` and `1, -1, 1`. White and green
together are yellow and cyan together. -/
theorem white (R G B Y C W : Fin 3 → ℝ) (hR : R = ![1, 0, 0]) (hG : G = ![0, 1, 0])
    (hB : B = ![0, 0, 1]) (hY : Y = ![1, 1, 0]) (hC : C = ![0, 1, 1]) (hW : W = ![1, 1, 1]) :
    (∃ b : Basis (Fin 3) ℝ (Fin 3 → ℝ), ⇑b = ![R, G, B] ∧ ⇑(b.repr W) = ![1, 1, 1]) ∧
    (∃ b : Basis (Fin 3) ℝ (Fin 3 → ℝ), ⇑b = ![Y, G, B] ∧ ⇑(b.repr W) = ![1, 0, 1]) ∧
    (∃ b : Basis (Fin 3) ℝ (Fin 3 → ℝ), ⇑b = ![Y, G, C] ∧ ⇑(b.repr W) = ![1, -1, 1]) ∧
    W + G = Y + C := by
  subst hR hG hB hY hC hW
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨b, h, r⟩ := basis_of_coordinates (K := ℝ) (V := Fin 3 → ℝ)
      { toFun := fun x => ![x 0, x 1, x 2]
        map_add' := fun x y => by ext i; fin_cases i <;> simp
        map_smul' := fun x y => by ext i; fin_cases i <;> simp }
      (fun x hx => by
        have h0 := congrFun hx 0; have h1 := congrFun hx 1; have h2 := congrFun hx 2
        simp at h0 h1 h2
        ext i; fin_cases i <;> simp [h0, h1, h2])
      ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]
      (fun i => by ext j; fin_cases i <;> fin_cases j <;> simp)
    refine ⟨b, funext h, funext fun i => ?_⟩
    rw [r]; fin_cases i <;> simp
  · obtain ⟨b, h, r⟩ := basis_of_coordinates (K := ℝ) (V := Fin 3 → ℝ)
      { toFun := fun x => ![x 0, x 1 - x 0, x 2]
        map_add' := fun x y => by ext i; fin_cases i <;> simp; ring
        map_smul' := fun x y => by ext i; fin_cases i <;> simp; ring }
      (fun x hx => by
        have h0 := congrFun hx 0; have h1 := congrFun hx 1; have h2 := congrFun hx 2
        simp at h0 h1 h2
        ext i; fin_cases i <;> simp <;> linarith)
      ![![1, 1, 0], ![0, 1, 0], ![0, 0, 1]]
      (fun i => by ext j; fin_cases i <;> fin_cases j <;> simp)
    refine ⟨b, funext h, funext fun i => ?_⟩
    rw [r]; fin_cases i <;> simp
  · obtain ⟨b, h, r⟩ := basis_of_coordinates (K := ℝ) (V := Fin 3 → ℝ)
      { toFun := fun x => ![x 0, x 1 - x 0 - x 2, x 2]
        map_add' := fun x y => by ext i; fin_cases i <;> simp; ring
        map_smul' := fun x y => by ext i; fin_cases i <;> simp; ring }
      (fun x hx => by
        have h0 := congrFun hx 0; have h1 := congrFun hx 1; have h2 := congrFun hx 2
        simp at h0 h1 h2
        ext i; fin_cases i <;> simp <;> linarith)
      ![![1, 1, 0], ![0, 1, 0], ![0, 1, 1]]
      (fun i => by ext j; fin_cases i <;> fin_cases j <;> simp)
    refine ⟨b, funext h, funext fun i => ?_⟩
    rw [r]; fin_cases i <;> simp
  · ext i; fin_cases i <;> norm_num

/-! ### The table -/

section Table

open Polynomial

/-- The first line on polynomials: `1, x, x²` is a basis of the real polynomials of degree at most `2`,
and the coordinates are the coefficients. -/
theorem table_coefficients : ∃ B : Basis (Fin 3) ℝ (degreeLE ℝ 2),
    (∀ i, (B i : ℝ[X]) = X ^ (i : ℕ)) ∧ ∀ p i, B.repr p i = (p : ℝ[X]).coeff i := by
  have mem : ∀ i : Fin 3, (X ^ (i : ℕ) : ℝ[X]) ∈ degreeLE ℝ 2 := fun i =>
    mem_degreeLE.2 ((degree_X_pow_le _).trans (by exact_mod_cast Nat.le_of_lt_succ i.2))
  obtain ⟨B, h, r⟩ := basis_of_coordinates
    ((LinearMap.pi fun i : Fin 3 => lcoeff ℝ (i : ℕ)).domRestrict (degreeLE ℝ 2))
    (fun p hp => Subtype.ext (by
      ext n
      by_cases hn : n < 3
      · exact congrFun hp ⟨n, hn⟩
      · exact coeff_eq_zero_of_degree_lt ((mem_degreeLE.1 p.2).trans_lt
          (by exact_mod_cast not_lt.1 hn))))
    (fun i => ⟨X ^ (i : ℕ), mem i⟩)
    (fun i => by
      ext j
      simp [coeff_X_pow, Pi.single_apply, Fin.ext_iff])
  exact ⟨B, fun i => by rw [h], fun p i => r p i⟩

/-- The second line on polynomials: for each of the places `0, 1, 2` exactly one polynomial of degree at
most `2` is `1` there and `0` at the other two. The three are a basis, and the coordinates are the values
at `0, 1, 2`. -/
theorem table_values :
    (∀ i : Fin 3, ∃! p : degreeLE ℝ 2,
      ∀ j : Fin 3, (p : ℝ[X]).eval ((j : ℕ) : ℝ) = if j = i then 1 else 0) ∧
    ∀ b : Fin 3 → degreeLE ℝ 2,
      (∀ i j : Fin 3, (b i : ℝ[X]).eval ((j : ℕ) : ℝ) = if j = i then 1 else 0) →
      ∃ B : Basis (Fin 3) ℝ (degreeLE ℝ 2),
        (∀ i, B i = b i) ∧ ∀ p i, B.repr p i = (p : ℝ[X]).eval ((i : ℕ) : ℝ) := by
  let φ : degreeLE ℝ 2 →ₗ[ℝ] (Fin 3 → ℝ) :=
    (LinearMap.pi fun i : Fin 3 => leval ((i : ℕ) : ℝ)).domRestrict (degreeLE ℝ 2)
  have form : ∀ p : degreeLE ℝ 2, ∃ a b c : ℝ, (p : ℝ[X]) = C a + C b * X + C c * X ^ 2 := fun p => by
    have h : (p : ℝ[X]).natDegree < 3 :=
      Nat.lt_succ_of_le (natDegree_le_iff_degree_le.2 (mem_degreeLE.1 p.2))
    refine ⟨(p : ℝ[X]).coeff 0, (p : ℝ[X]).coeff 1, (p : ℝ[X]).coeff 2,
      (as_sum_range_C_mul_X_pow' (p : ℝ[X]) h).trans ?_⟩
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one, pow_one]
  have inj : ∀ p, φ p = 0 → p = 0 := fun p hp => by
    obtain ⟨a, b, c, e⟩ := form p
    have h0 : (p : ℝ[X]).eval ((0 : ℕ) : ℝ) = 0 := congrFun hp 0
    have h1 : (p : ℝ[X]).eval ((1 : ℕ) : ℝ) = 0 := congrFun hp 1
    have h2 : (p : ℝ[X]).eval ((2 : ℕ) : ℝ) = 0 := congrFun hp 2
    rw [e] at h0 h1 h2
    simp at h0 h1 h2
    have ha : a = 0 := h0
    have hb : b = 0 := by linarith
    have hc : c = 0 := by linarith
    exact Subtype.ext (by rw [e, ha, hb, hc]; simp)
  have mem : ∀ a b c : ℝ, C a * X ^ 2 + C b * X + C c ∈ degreeLE ℝ 2 := fun a b c =>
    mem_degreeLE.2 degree_quadratic_le
  refine ⟨fun i => ?_, fun b hb => ?_⟩
  · have ex : ∃ p : degreeLE ℝ 2,
        ∀ j : Fin 3, (p : ℝ[X]).eval ((j : ℕ) : ℝ) = if j = i then 1 else 0 := by
      fin_cases i
      · exact ⟨⟨_, mem (1 / 2) (-3 / 2) 1⟩, fun j => by fin_cases j <;> simp <;> norm_num⟩
      · exact ⟨⟨_, mem (-1) 2 0⟩, fun j => by fin_cases j <;> simp <;> norm_num⟩
      · exact ⟨⟨_, mem (1 / 2) (-1 / 2) 0⟩, fun j => by fin_cases j <;> simp <;> norm_num⟩
    obtain ⟨p, hp⟩ := ex
    refine ⟨p, hp, fun q hq => sub_eq_zero.1 (inj _ (funext fun j => ?_))⟩
    have : φ (q - p) j = (q : ℝ[X]).eval ((j : ℕ) : ℝ) - (p : ℝ[X]).eval ((j : ℕ) : ℝ) := by
      rw [map_sub]; rfl
    rw [this, hq, hp, sub_self]; rfl
  · obtain ⟨B, h, r⟩ := basis_of_coordinates φ inj b (fun i => funext fun j => by
      rw [Pi.single_apply]; exact hb i j)
    exact ⟨B, h, fun p i => r p i⟩

/-- The set of all numbers `a + b√2` with rational `a` and `b`, as a space over `ℚ`. -/
def rootTwo : Submodule ℚ ℝ where
  carrier := {x | ∃ a b : ℚ, x = a + b * √2}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact ⟨a + c, b + d, by push_cast; ring⟩
  smul_mem' := by
    rintro t _ ⟨a, b, rfl⟩
    exact ⟨t * a, t * b, by rw [Rat.smul_def]; push_cast; ring⟩

/-- `1, √2` is a basis over `ℚ` of the numbers `a + b√2`, with the coordinates `a` and `b`. -/
theorem table_root : ∃ B : Basis (Fin 2) ℚ rootTwo,
    (B 0 : ℝ) = 1 ∧ (B 1 : ℝ) = √2 ∧
    ∀ (x : rootTwo) (a b : ℚ), (x : ℝ) = a + b * √2 → B.repr x 0 = a ∧ B.repr x 1 = b := by
  let e : Fin 2 → rootTwo := ![⟨1, 1, 0, by simp⟩, ⟨√2, 0, 1, by simp⟩]
  have val : ∀ g : Fin 2 → ℚ, ((∑ i, g i • e i : rootTwo) : ℝ) = g 0 + g 1 * √2 := fun g => by
    simp [e, Fin.sum_univ_two, Rat.smul_def]
  have li : LinearIndependent ℚ e := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h : (g 0 : ℝ) + g 1 * √2 = 0 := by rw [← val, hg]; rfl
    have h1 : g 1 = 0 := by
      by_contra h1
      refine irrational_sqrt_two ⟨-g 0 / g 1, ?_⟩
      have : (g 1 : ℝ) ≠ 0 := by exact_mod_cast h1
      push_cast
      rw [div_eq_iff this]; linarith
    have h0 : g 0 = 0 := by rw [h1] at h; simpa using h
    intro i; fin_cases i
    exacts [h0, h1]
  have sp : ⊤ ≤ Submodule.span ℚ (Set.range e) := by
    rintro ⟨_, a, b, rfl⟩ -
    rw [Submodule.mem_span_range_iff_exists_fun]
    exact ⟨![a, b], Subtype.ext (by rw [val]; simp)⟩
  refine ⟨Basis.mk li sp, by simp [e], by simp [e], fun x a b hx => ?_⟩
  have : x = ∑ i, ![a, b] i • Basis.mk li sp i :=
    Subtype.ext (by simp only [Basis.mk_apply]; rw [val, hx]; simp)
  constructor
  · rw [this, Basis.repr_sum_self]; rfl
  · rw [this, Basis.repr_sum_self]; rfl

/-- The real sequences in which each term is the sum of the two before it. -/
def sumSequences : Submodule ℝ (ℕ → ℝ) where
  carrier := {f | ∀ n, f (n + 2) = f (n + 1) + f n}
  zero_mem' := fun n => by simp
  add_mem' := fun {f g} hf hg n => by simp only [Pi.add_apply, hf n, hg n]; ring
  smul_mem' := fun t f hf n => by simp only [Pi.smul_apply, smul_eq_mul, hf n]; ring

/-- In the space of these sequences there is exactly one that begins `1, 0` and exactly one that begins
`0, 1`. The two are a basis, and the coordinates are the first two terms. -/
theorem table_sequences :
    (∀ s t : ℝ, ∃! f : sumSequences, (f : ℕ → ℝ) 0 = s ∧ (f : ℕ → ℝ) 1 = t) ∧
    ∃ B : Basis (Fin 2) ℝ sumSequences,
      ((B 0 : ℕ → ℝ) 0 = 1 ∧ (B 0 : ℕ → ℝ) 1 = 0) ∧
      ((B 1 : ℕ → ℝ) 0 = 0 ∧ (B 1 : ℕ → ℝ) 1 = 1) ∧
      ∀ f, B.repr f 0 = (f : ℕ → ℝ) 0 ∧ B.repr f 1 = (f : ℕ → ℝ) 1 := by
  let φ : sumSequences →ₗ[ℝ] (Fin 2 → ℝ) :=
    (LinearMap.pi fun i : Fin 2 => LinearMap.proj (i : ℕ)).domRestrict sumSequences
  have inj : ∀ f, φ f = 0 → f = 0 := fun f hf => by
    have h : ∀ n, (f : ℕ → ℝ) n = 0 ∧ (f : ℕ → ℝ) (n + 1) = 0 := fun n => by
      induction n with
      | zero => exact ⟨congrFun hf 0, congrFun hf 1⟩
      | succ n ih => exact ⟨ih.2, by rw [f.2 n, ih.1, ih.2, add_zero]⟩
    exact Subtype.ext (funext fun n => (h n).1)
  have fib : ∀ n, (Nat.fib (n + 2) : ℝ) = Nat.fib (n + 1) + Nat.fib n := fun n => by
    rw [Nat.fib_add_two]; push_cast; ring
  let q : sumSequences := ⟨fun n => Nat.fib n, fib⟩
  let p : sumSequences := ⟨fun n => Nat.fib (n + 1) - Nat.fib n, fun n => by
    have h1 := fib n; have h2 := fib (n + 1)
    simp only [add_assoc] at h1 h2 ⊢
    norm_num at h1 h2 ⊢
    linarith⟩
  obtain ⟨B, h, r⟩ := basis_of_coordinates φ inj ![p, q] (fun i => by
    ext j; fin_cases i <;> fin_cases j <;> simp [φ, p, q])
  refine ⟨fun s t => ⟨s • p + t • q, by simp [p, q], fun f hf => ?_⟩, B, ?_, ?_,
    fun f => ⟨r f 0, r f 1⟩⟩
  · refine sub_eq_zero.1 (inj _ (funext fun j => ?_))
    fin_cases j
    · simp [φ, p, q, hf.1]
    · simp [φ, p, q, hf.2]
  · rw [h]; simp [p]
  · rw [h]; simp [q]

/-- The twice differentiable functions from `ℝ` to `ℝ` with `f'' = -f`. -/
def waves : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | Differentiable ℝ f ∧ Differentiable ℝ (deriv f) ∧ ∀ x, deriv (deriv f) x = -f x}
  zero_mem' := by
    have : deriv (0 : ℝ → ℝ) = 0 := by ext x; simp
    refine ⟨differentiable_const 0, ?_, fun x => ?_⟩
    · rw [this]; exact differentiable_const 0
    · rw [this, this]; simp
  add_mem' := by
    rintro f g ⟨hf, hf', ef⟩ ⟨hg, hg', eg⟩
    have : deriv (f + g) = deriv f + deriv g := funext fun x => deriv_add (hf x) (hg x)
    refine ⟨hf.add hg, this ▸ hf'.add hg', fun x => ?_⟩
    rw [this, deriv_add (hf' x) (hg' x), ef, eg, Pi.add_apply]; ring
  smul_mem' := by
    rintro t f ⟨hf, hf', ef⟩
    have : deriv (t • f) = t • deriv f := funext fun x => deriv_const_smul t (hf x)
    refine ⟨hf.const_smul t, this ▸ hf'.const_smul t, fun x => ?_⟩
    rw [this, deriv_const_smul t (hf' x), ef, Pi.smul_apply, smul_neg]

/-- `cos, sin` is a basis of the functions with `f'' = -f`, and the coordinates are `f 0` and `f' 0`. -/
theorem table_waves : ∃ B : Basis (Fin 2) ℝ waves,
    (B 0 : ℝ → ℝ) = Real.cos ∧ (B 1 : ℝ → ℝ) = Real.sin ∧
    ∀ f, B.repr f 0 = (f : ℝ → ℝ) 0 ∧ B.repr f 1 = deriv (f : ℝ → ℝ) 0 := by
  let φ : waves →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun f => ![(f : ℝ → ℝ) 0, deriv (f : ℝ → ℝ) 0]
      map_add' := fun f g => by
        have : deriv ((f : ℝ → ℝ) + (g : ℝ → ℝ)) 0 = deriv (f : ℝ → ℝ) 0 + deriv (g : ℝ → ℝ) 0 :=
          deriv_add (f.2.1 0) (g.2.1 0)
        ext i; fin_cases i <;> simp [this]
      map_smul' := fun t f => by
        have : deriv (t • (f : ℝ → ℝ)) 0 = t • deriv (f : ℝ → ℝ) 0 := deriv_const_smul t (f.2.1 0)
        ext i; fin_cases i
        · simp
        · exact this }
  have inj : ∀ f, φ f = 0 → f = 0 := by
    rintro ⟨f, hf, hf', ef⟩ h
    have h0 : f 0 = 0 := congrFun h 0
    have h1 : deriv f 0 = 0 := congrFun h 1
    have d : ∀ x, HasDerivAt (fun t => f t ^ 2 + deriv f t ^ 2) 0 x := fun x => by
      have := ((hf x).hasDerivAt.pow 2).add ((hf' x).hasDerivAt.pow 2)
      rw [ef] at this
      convert this using 1
      simp; ring
    refine Subtype.ext (funext fun x => ?_)
    have c := is_const_of_deriv_eq_zero (fun x => (d x).differentiableAt) (fun x => (d x).deriv) x 0
    simp only [h0, h1] at c
    have : f x ^ 2 = 0 := by nlinarith [sq_nonneg (f x), sq_nonneg (deriv f x)]
    simpa using this
  have dc : deriv Real.cos = fun x => -Real.sin x := funext fun x => Real.deriv_cos
  let c : waves := ⟨Real.cos, Real.differentiable_cos, by rw [dc]; exact Real.differentiable_sin.neg,
    fun x => by rw [dc]; exact (Real.hasDerivAt_sin x).neg.deriv⟩
  let s : waves := ⟨Real.sin, Real.differentiable_sin, by
    rw [Real.deriv_sin]; exact Real.differentiable_cos, fun x => by rw [Real.deriv_sin, dc]⟩
  obtain ⟨B, h, r⟩ := basis_of_coordinates φ inj ![c, s] (fun i => by
    ext j; fin_cases i <;> fin_cases j <;> simp [φ, c, s])
  exact ⟨B, by rw [h]; rfl, by rw [h]; rfl, fun f => ⟨r f 0, r f 1⟩⟩

/-- The subsets of a set as a space over the field with two elements. `AsBoolRing` is Mathlib's name for
the subsets with the symmetric difference as sum. -/
instance subsetSpace (α : Type u) [DecidableEq α] : Module (ZMod 2) (AsBoolRing (Finset α)) :=
  AddCommGroup.zmodModule fun x => by
    rw [two_nsmul]
    exact congrArg toBoolRing (symmDiff_self (ofBoolRing x))

/-- In the space of the subsets of a finite set the sum is the symmetric difference, the subsets with one
element are a basis, and the coordinate at an element is `1` when it is in the subset and `0` when not. -/
theorem table_subsets (α : Type u) [Fintype α] [DecidableEq α] :
    (∀ A B : Finset α, toBoolRing A + toBoolRing B = toBoolRing (symmDiff A B)) ∧
    ∃ B : Basis α (ZMod 2) (AsBoolRing (Finset α)),
      (∀ a, B a = toBoolRing {a}) ∧
      ∀ (A : Finset α) (a : α), B.repr (toBoolRing A) a = if a ∈ A then 1 else 0 := by
  let ψ : AsBoolRing (Finset α) →+ (α → ZMod 2) :=
    { toFun := fun A a => if a ∈ ofBoolRing A then 1 else 0
      map_zero' := funext fun a => by
        change (if a ∈ (∅ : Finset α) then (1 : ZMod 2) else 0) = 0
        simp
      map_add' := fun A B => funext fun a => by
        change (if a ∈ symmDiff (ofBoolRing A) (ofBoolRing B) then (1 : ZMod 2) else 0) =
          (if a ∈ ofBoolRing A then 1 else 0) + (if a ∈ ofBoolRing B then 1 else 0)
        by_cases h1 : a ∈ ofBoolRing A <;> by_cases h2 : a ∈ ofBoolRing B <;>
          simp [Finset.mem_symmDiff, h1, h2]
        decide }
  obtain ⟨B, h, r⟩ := basis_of_coordinates (ψ.toZModLinearMap 2)
    (fun A hA => by
      refine congrArg toBoolRing (Finset.eq_empty_iff_forall_notMem.2 fun a ha => ?_)
      have : (if a ∈ ofBoolRing A then (1 : ZMod 2) else 0) = 0 := congrFun hA a
      have ha' : a ∈ ofBoolRing A := ha
      simp [ha'] at this)
    (fun a => toBoolRing {a})
    (fun a => funext fun b => by
      rw [Pi.single_apply]
      change (if b ∈ ({a} : Finset α) then (1 : ZMod 2) else 0) = _
      simp)
  exact ⟨fun A B => rfl, B, h, fun A a => r _ a⟩

/-- `lin.coords.basis#table`: the lines of the first table, from the polynomials to the zero space. -/
theorem table :
    (∃ B : Basis (Fin 3) ℝ (degreeLE ℝ 2),
      (∀ i, (B i : ℝ[X]) = X ^ (i : ℕ)) ∧ ∀ p i, B.repr p i = (p : ℝ[X]).coeff i) ∧
    ((∀ i : Fin 3, ∃! p : degreeLE ℝ 2,
        ∀ j : Fin 3, (p : ℝ[X]).eval ((j : ℕ) : ℝ) = if j = i then 1 else 0) ∧
      ∀ b : Fin 3 → degreeLE ℝ 2,
        (∀ i j : Fin 3, (b i : ℝ[X]).eval ((j : ℕ) : ℝ) = if j = i then 1 else 0) →
        ∃ B : Basis (Fin 3) ℝ (degreeLE ℝ 2),
          (∀ i, B i = b i) ∧ ∀ p i, B.repr p i = (p : ℝ[X]).eval ((i : ℕ) : ℝ)) ∧
    (∃ B : Basis (Fin 2) ℚ rootTwo, (B 0 : ℝ) = 1 ∧ (B 1 : ℝ) = √2 ∧
      ∀ (x : rootTwo) (a b : ℚ), (x : ℝ) = a + b * √2 → B.repr x 0 = a ∧ B.repr x 1 = b) ∧
    ((∀ s t : ℝ, ∃! f : sumSequences, (f : ℕ → ℝ) 0 = s ∧ (f : ℕ → ℝ) 1 = t) ∧
      ∃ B : Basis (Fin 2) ℝ sumSequences,
        ((B 0 : ℕ → ℝ) 0 = 1 ∧ (B 0 : ℕ → ℝ) 1 = 0) ∧
        ((B 1 : ℕ → ℝ) 0 = 0 ∧ (B 1 : ℕ → ℝ) 1 = 1) ∧
        ∀ f, B.repr f 0 = (f : ℕ → ℝ) 0 ∧ B.repr f 1 = (f : ℕ → ℝ) 1) ∧
    (∃ B : Basis (Fin 2) ℝ waves,
      (B 0 : ℝ → ℝ) = Real.cos ∧ (B 1 : ℝ → ℝ) = Real.sin ∧
      ∀ f, B.repr f 0 = (f : ℝ → ℝ) 0 ∧ B.repr f 1 = deriv (f : ℝ → ℝ) 0) ∧
    (∀ (α : Type u) [Fintype α] [DecidableEq α],
      (∀ A B : Finset α, toBoolRing A + toBoolRing B = toBoolRing (symmDiff A B)) ∧
      ∃ B : Basis α (ZMod 2) (AsBoolRing (Finset α)),
        (∀ a, B a = toBoolRing {a}) ∧
        ∀ (A : Finset α) (a : α), B.repr (toBoolRing A) a = if a ∈ A then 1 else 0) ∧
    (∀ (K : Type v) (V : Type w) [Field K] [AddCommGroup V] [Module K V], (∀ x : V, x = 0) →
      ∀ (ι : Type u) [IsEmpty ι], Nonempty (Basis ι K V)) :=
  ⟨table_coefficients, table_values, table_root, table_sequences, table_waves,
    fun α _ _ => table_subsets α, fun _ _ _ _ _ h _ _ =>
      haveI := subsingleton_of_forall_eq 0 h
      ⟨Basis.empty _⟩⟩

end Table

/-- The coordinate of `x` at `b j` is the only scalar `d` for which `x - d • b j` is in the span of the
other members. -/
theorem sub_mem_span_iff {K : Type u} {V : Type v} {ι : Type w} [Field K] [AddCommGroup V] [Module K V]
    (b : Basis ι K V) (x : V) (j : ι) (d : K) :
    x - d • b j ∈ Submodule.span K (b '' {i | i ≠ j}) ↔ d = b.repr x j := by
  rw [b.mem_span_image]
  have e : b.repr (x - d • b j) j = b.repr x j - d := by simp
  constructor
  · intro h
    by_contra hd
    exact h (Finsupp.mem_support_iff.2 (e.trans_ne (sub_ne_zero.2 (Ne.symm hd)))) rfl
  · rintro rfl i hi rfl
    exact Finsupp.mem_support_iff.1 hi (e.trans (sub_self _))

/-- `lin.coords.basis#only-the-span`: let `b` be a basis and `x = ∑ cᵢ bᵢ`. Then `c j` is the only scalar
`d` for which `x - d • b j` is in the span of the other members. So two bases that share a member, and
whose other members have the same span, give every vector the same coordinate at that member. -/
theorem only_the_span {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V] :
    (∀ (ι : Type w) (b : Basis ι K V) (c : ι →₀ K) (x : V), x = (c.sum fun i a => a • b i) →
      ∀ (j : ι) (d : K), x - d • b j ∈ Submodule.span K (b '' {i | i ≠ j}) ↔ d = c j) ∧
    (∀ (ι : Type w) (ι' : Type z) (b : Basis ι K V) (b' : Basis ι' K V) (j : ι) (j' : ι'),
      b j = b' j' →
      Submodule.span K (b '' {i | i ≠ j}) = Submodule.span K (b' '' {i | i ≠ j'}) →
      ∀ x, b.repr x j = b'.repr x j') := by
  refine ⟨?_, fun ι ι' b b' j j' h hs x => ?_⟩
  · rintro ι b c _ rfl j d
    rw [sub_mem_span_iff]
    have : b.repr (c.sum fun i a => a • b i) = c := b.repr_linearCombination c
    rw [this]
  · rw [← sub_mem_span_iff b', ← hs, ← h, sub_mem_span_iff]

end Arche.Drills.Claims.BasisPageA
