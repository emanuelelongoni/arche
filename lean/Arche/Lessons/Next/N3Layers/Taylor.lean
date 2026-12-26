import Arche.Lessons.Next.N3Layers.FirstOrder
import Arche.Lessons.Next.N3Layers.SharedRational
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# A Taylor formula that ends

`L = 𝔽₃(x)` is `RatFunc (ZMod 3)` and `K = 𝔽₃(x³)`.
-/

open Module Polynomial IntermediateField TrivSqZeroExt

namespace Arche.Lessons.Next.N3Layers.Taylor

open Arche.Lessons.MissingAlgebra.Descent.Derivations

section General
variable {K L : Type*} [Field K] [Field L] [Algebra K L] {x : L}

/-- Every `f` is `u + v x + w x²` in exactly one way. -/
theorem expansion (hx : Gen K 3 ![x]) (f : L) :
    ∃! c : K × K × K, f = algebraMap K L c.1 + algebraMap K L c.2.1 * x +
      algebraMap K L c.2.2 * x ^ 2 := by
  obtain ⟨b₀, hb₀⟩ := hx
  let b : Basis (Fin 3) K L := b₀.reindex (Equiv.funUnique (Fin 1) (Fin 3))
  have hb : ∀ k, b k = x ^ (k : ℕ) := fun k => by
    rw [Basis.reindex_apply, hb₀]
    simp
  have hsum : ∀ c : Fin 3 → K, ∑ k, c k • b k =
      algebraMap K L (c 0) + algebraMap K L (c 1) * x + algebraMap K L (c 2) * x ^ 2 := fun c => by
    simp [Fin.sum_univ_three, hb, Algebra.smul_def]
  refine ⟨(b.repr f 0, b.repr f 1, b.repr f 2), ?_, ?_⟩
  · exact (b.sum_repr f).symm.trans (hsum _)
  · rintro ⟨u, v, w⟩ h
    have h1 : f = ∑ k, ![u, v, w] k • b k := h.trans (hsum ![u, v, w]).symm
    have h2 := fun k => congrFun (b.repr_sum_self ![u, v, w]) k
    rw [← h1] at h2
    exact Prod.ext (h2 0).symm (Prod.ext (h2 1).symm (h2 2).symm)

/-- The first and the second derivative of `u + v x + w x²`. -/
theorem derivatives (D : Derivation K L L) (h1 : D x = 1) (u v w : K) :
    let f := algebraMap K L u + algebraMap K L v * x + algebraMap K L w * x ^ 2
    D f = algebraMap K L v + 2 * algebraMap K L w * x ∧ D (D f) = 2 * algebraMap K L w := by
  have h2 : D (2 : L) = 0 := by
    have := D.map_natCast 2
    rwa [Nat.cast_ofNat] at this
  have e : D (algebraMap K L u + algebraMap K L v * x + algebraMap K L w * x ^ 2) =
      algebraMap K L v + 2 * algebraMap K L w * x := by
    simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, D.map_algebraMap, h1,
      smul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  refine ⟨e, ?_⟩
  rw [e]
  simp only [map_add, Derivation.leibniz, D.map_algebraMap, h1, h2, smul_eq_mul]
  ring

/-- The constants: `w = -f''`, `v = f' - 2 w x`, `u = f - v x - w x²`. -/
theorem constants (h3 : (3 : L) = 0) (D : Derivation K L L) (h1 : D x = 1) {f : L} {u v w : K}
    (hf : f = algebraMap K L u + algebraMap K L v * x + algebraMap K L w * x ^ 2) :
    algebraMap K L w = -D (D f) ∧ algebraMap K L v = D f - 2 * algebraMap K L w * x ∧
      algebraMap K L u = f - algebraMap K L v * x - algebraMap K L w * x ^ 2 := by
  obtain ⟨e1, e2⟩ := derivatives D h1 u v w
  rw [← hf] at e1 e2
  refine ⟨?_, ?_, ?_⟩
  · rw [e2]; linear_combination algebraMap K L w * h3
  · rw [e1]; ring
  · rw [hf]; ring

/-- The derivatives in the example `f = x⁷ + x⁵ + 2x³ + x`. -/
theorem example_derivatives (h3 : (3 : L) = 0) (D : Derivation K L L) (h1 : D x = 1) :
    D (x ^ 7 + x ^ 5 + 2 * x ^ 3 + x) = x ^ 6 + 2 * x ^ 4 + 1 ∧
    D (x ^ 6 + 2 * x ^ 4 + 1) = 2 * x ^ 3 := by
  have h2 : D (2 : L) = 0 := by
    have := D.map_natCast 2
    rwa [Nat.cast_ofNat] at this
  constructor
  · simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, h1, h2, smul_eq_mul,
      nsmul_eq_mul]
    push_cast
    linear_combination (2 * x ^ 6 + x ^ 4 + 2 * x ^ 2) * h3
  · simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, h1, h2, smul_eq_mul,
      nsmul_eq_mul, D.map_one_eq_zero]
    push_cast
    linear_combination (2 * x ^ 5 + 2 * x ^ 3) * h3

variable [CharP L 3]

/-- An embedding over `K` into a field sends `x` to a root of `X³ - x³ = (X - x)³`: it stays. -/
theorem stays (hx : Gen K 3 ![x]) (h : Powers K L 3) {Ω : Type*} [Field Ω] (σ τ : L →+* Ω)
    (hK : ∀ c : K, σ (algebraMap K L c) = τ (algebraMap K L c)) :
    X ^ 3 - C (τ x ^ 3) = (X - C (τ x)) ^ 3 ∧ (X ^ 3 - C (τ x ^ 3)).IsRoot (σ x) ∧ σ = τ := by
  have : CharP Ω 3 := charP_of_injective_ringHom τ.injective 3
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h1 : X ^ 3 - C (τ x ^ 3) = (X - C (τ x)) ^ 3 := by rw [sub_pow_char, ← C_pow]
  obtain ⟨c, hc⟩ := h x
  have h2 : (X ^ 3 - C (τ x ^ 3)).IsRoot (σ x) := by
    rw [IsRoot, eval_sub, eval_pow, eval_X, eval_C, ← map_pow, ← map_pow, ← hc, hK, sub_self]
  refine ⟨h1, h2, RingHom.ext fun f => ?_⟩
  have h3 : σ x = τ x := by
    rw [h1, IsRoot, eval_pow, eval_sub, eval_X, eval_C] at h2
    exact sub_eq_zero.1 (pow_eq_zero_iff three_ne_zero |>.1 h2)
  obtain ⟨⟨u, v, w⟩, hf, -⟩ := expansion hx f
  rw [hf]
  simp only [map_add, map_mul, map_pow, hK, h3]

/-- In `L[ε]` the equation `X³ = x³` has the solution `x + ε`, which is not `x`, and
`f ↦ f + f' ε` is the only homomorphism that fixes `K` and sends `x` to `x + ε`. -/
theorem moves (hx : Gen K 3 ![x]) (D : Derivation K L L) (h1 : D x = 1) :
    (inl x + DualNumber.eps : DualNumber L) ^ 3 = inl (x ^ 3) ∧
    (inl x + DualNumber.eps : DualNumber L) ≠ inl x ∧
    ∃ φ : L →+* DualNumber L, (∀ f, φ f = inl f + D f • DualNumber.eps) ∧
      ∀ ψ : L →+* DualNumber L, (∀ c : K, ψ (algebraMap K L c) = inl (algebraMap K L c)) →
        ψ x = inl x + DualNumber.eps → ψ = φ := by
  have h3 : (3 : L) = 0 := by exact_mod_cast CharP.cast_eq_zero L 3
  have he : (DualNumber.eps : DualNumber L) ^ 2 = 0 := by rw [pow_two, DualNumber.eps_mul_eps]
  have h3' : (3 : DualNumber L) = 0 := by
    have := congrArg (inlHom L L) h3
    rwa [map_ofNat, map_zero] at this
  obtain ⟨φ, hφ, hφK⟩ := (FirstOrder.partA (M := K) D).2
    ((FirstOrder.isDer_iff (M := K) D).2 ⟨D, rfl⟩)
  refine ⟨?_, ?_, φ, hφ, fun ψ hψ hψx => RingHom.ext fun f => ?_⟩
  · have : (inl x + DualNumber.eps : DualNumber L) ^ 3 = inl x ^ 3 := by
      linear_combination (inl x ^ 2 * DualNumber.eps) * h3' + (3 * inl x + DualNumber.eps) * he
    rw [this, ← inl_pow]
  · intro h
    have := congrArg TrivSqZeroExt.snd h
    simp at this
  · have hφx : φ x = inl x + DualNumber.eps := by rw [hφ, h1, one_smul]
    obtain ⟨⟨u, v, w⟩, hf, -⟩ := expansion hx f
    rw [hf]
    simp only [map_add, map_mul, map_pow, hψ, hφK, hψx, hφx]

end General

instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- `𝔽₃(x)`. -/
abbrev L := RatFunc (ZMod 3)

/-- The variable. -/
noncomputable abbrev x : L := RatFunc.X

/-- `𝔽₃(x³)`. -/
noncomputable def K : IntermediateField (ZMod 3) L := adjoin (ZMod 3) {x ^ 3}

theorem x_cube_mem : x ^ 3 ∈ K := subset_adjoin _ _ rfl

/-- `1, x, x²` are a basis of `L` over `K`, and `L³ ⊆ K`. -/
theorem basis : Powers K L 3 ∧ FiniteDimensional K L ∧ finrank K L = 3 ^ 1 ∧ Gen K 3 ![x] := by
  refine SharedRational.rational ?_ ?_ ?_ ?_
  · rw [algebraicIndependent_unique_type_iff]
    exact RatFunc.transcendental_X
  · rw [Matrix.range_cons, Matrix.range_empty, Set.union_empty]
    exact RatFunc.adjoin_X
  · intro c
    have : (Set.range fun i => (![x] : Fin 1 → L) i ^ 3) = {x ^ 3} := by
      ext z; simp
    rw [this]
    exact c.2
  · intro i
    fin_cases i
    exact ⟨⟨_, x_cube_mem⟩, rfl⟩

theorem three_zero : (3 : L) = 0 := by
  have h : algebraMap (ZMod 3) L 3 = 0 := by rw [show (3 : ZMod 3) = 0 by decide, map_zero]
  rwa [map_ofNat] at h

instance : CharP L 3 := charP_of_injective_algebraMap (algebraMap (ZMod 3) L).injective 3

/-- The derivative: the derivation of `L` over `K` with `x ↦ 1`. On polynomials it is `f ↦ f'`. -/
theorem derivative_exists : ∃! D : Derivation K L L, D x = 1 := by
  obtain ⟨D, hD, hu⟩ := prescribe basis.1 basis.2.2.2 ![1]
  refine ⟨D, hD 0, fun E hE => hu E fun i => ?_⟩
  fin_cases i
  exact hE

theorem on_polynomials (D : Derivation K L L) (h1 : D x = 1) (f : (ZMod 3)[X]) :
    D (algebraMap (ZMod 3)[X] L f) = algebraMap (ZMod 3)[X] L (derivative f) := by
  have hv : ∀ g : (ZMod 3)[X], algebraMap (ZMod 3)[X] L g = aeval x g := fun g => by
    rw [show x = algebraMap (ZMod 3)[X] L X from RatFunc.algebraMap_X.symm, aeval_algebraMap_apply,
      aeval_X_left_apply]
  have := FirstOrder.der_value ((FirstOrder.isDer_iff (M := ZMod 3) D).2
    ⟨D.restrictScalars (ZMod 3), rfl⟩) x f
  rw [hv, hv, this, h1, mul_one]

/-- The elements with the derivative `0` are those of `K`: every derivation over `K` is a multiple
of `D`, and their common zeros are the elements of `K`. -/
theorem zeros_eq (D : Derivation K L L) (h1 : D x = 1) (f : L) : D f = 0 ↔ f ∈ K := by
  have := basis.2.1
  constructor
  · intro hf
    obtain ⟨c, rfl⟩ := ((derivations basis.1).2.2 f).2 fun E => by
      have hE : E = E x • D := by
        refine (prescribe basis.1 basis.2.2.2 ![E x]).unique (fun i => ?_) fun i => ?_
        · fin_cases i; rfl
        · fin_cases i
          change E x * D x = E x
          rw [h1, mul_one]
      rw [hE, _root_.smul_apply, hf, smul_zero]
    exact c.2
  · exact fun hf => D.map_algebraMap ⟨f, hf⟩

/-- `fld.layers.eg-taylor`. Let `L = 𝔽₃(x)`, `K = 𝔽₃(x³)`, and let `D = d/dx` be the derivation over
`K` with `D(x) = 1`.
1. `D` exists, is unique, and is `f ↦ f'` on polynomials; `D(f) = 0` exactly for `f ∈ K`.
2. Every `f` is `u + v x + w x²` with unique `u, v, w ∈ K`; then `f' = v + 2wx`, `f'' = 2w`,
   `w = -f''`, `v = f' - 2wx` and `u = f - vx - wx²`.
3. For `f = x⁷ + x⁵ + 2x³ + x`: the derivatives, and `w = x³`, `v = x⁶ + 1`, `u = 2x³`.
4. Two embeddings of `L` into a field that agree on `K` are equal, as `X³ - x³ = (X - x)³`.
5. In `L[ε]`, `(x + ε)³ = x³`, and `f ↦ f + f' ε` is the homomorphism over `K` with `x ↦ x + ε`. -/
theorem taylor :
    (∃! D : Derivation K L L, D x = 1) ∧
    ∀ D : Derivation K L L, D x = 1 →
      (∀ f : (ZMod 3)[X], D (algebraMap (ZMod 3)[X] L f) = algebraMap (ZMod 3)[X] L (derivative f)) ∧
      (∀ f, D f = 0 ↔ f ∈ K) ∧
      (∀ f : L, ∃! c : K × K × K, f = c.1 + c.2.1 * x + c.2.2 * x ^ 2) ∧
      (∀ (f : L) (u v w : K), f = u + v * x + w * x ^ 2 →
        (D f = v + 2 * w * x ∧ D (D f) = 2 * w) ∧
        ((w : L) = -D (D f) ∧ (v : L) = D f - 2 * w * x ∧ (u : L) = f - v * x - w * x ^ 2)) ∧
      (let f := x ^ 7 + x ^ 5 + 2 * x ^ 3 + x;
        D f = x ^ 6 + 2 * x ^ 4 + 1 ∧ D (D f) = 2 * x ^ 3 ∧
        ∀ u v w : K, f = u + v * x + w * x ^ 2 →
          (w : L) = x ^ 3 ∧ (v : L) = x ^ 6 + 1 ∧ (u : L) = 2 * x ^ 3) ∧
      (∀ (Ω : Type*) [Field Ω] (σ τ : L →+* Ω), (∀ c ∈ K, σ c = τ c) →
        X ^ 3 - C (τ x ^ 3) = (X - C (τ x)) ^ 3 ∧ (X ^ 3 - C (τ x ^ 3)).IsRoot (σ x) ∧ σ = τ) ∧
      (inl x + DualNumber.eps : DualNumber L) ^ 3 = inl (x ^ 3) ∧
      (inl x + DualNumber.eps : DualNumber L) ≠ inl x ∧
      ∃ φ : L →+* DualNumber L, (∀ f, φ f = inl f + D f • DualNumber.eps) ∧
        ∀ ψ : L →+* DualNumber L, (∀ c : K, ψ c = inl (c : L)) →
          ψ x = inl x + DualNumber.eps → ψ = φ := by
  refine ⟨derivative_exists, fun D h1 => ⟨on_polynomials D h1, zeros_eq D h1,
    expansion basis.2.2.2, fun f u v w hf => ⟨?_, constants three_zero D h1 hf⟩, ?_,
    fun Ω _ σ τ h => stays basis.2.2.2 basis.1 σ τ fun c => h c c.2, moves basis.2.2.2 D h1⟩⟩
  · subst hf
    exact derivatives D h1 u v w
  · obtain ⟨e1, e2⟩ := example_derivatives three_zero D h1
    refine ⟨e1, e1 ▸ e2, fun u v w hf => ?_⟩
    obtain ⟨hw, hv, hu⟩ := constants three_zero D h1 hf
    rw [e1, e2] at hw
    rw [e1] at hv
    have h3 := three_zero
    have hw' : algebraMap K L w = x ^ 3 := by rw [hw]; linear_combination (-x ^ 3) * h3
    have hv' : algebraMap K L v = x ^ 6 + 1 := by rw [hv, hw']; ring
    exact ⟨hw', hv', by change algebraMap K L u = _; rw [hu, hv', hw']; ring⟩

end Arche.Lessons.Next.N3Layers.Taylor
