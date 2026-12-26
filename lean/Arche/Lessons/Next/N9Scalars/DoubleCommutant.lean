import Arche.Lessons.Next.N9Scalars.OneModule
import Arche.Lessons.First.L2Annihilate.Vector
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! What commutes with all that commutes with an operator (mod.scalars.double-commutant). -/

set_option autoImplicit false

namespace Arche.Lessons.Next.N9Scalars.DoubleCommutant

noncomputable section

open Module Polynomial
open Arche.Lessons.First.L2Annihilate.Equation (IsMinimal)
open Arche.Lessons.First.L2Annihilate.Vector (VectorMinimal vector independent)

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Step 1. (b) implies (a): what commutes with `T` commutes with the powers of `T` and with their
combinations. -/
theorem commutes_poly {T X : End K V} (h : X * T = T * X) (p : K[X]) :
    aeval T p * X = X * aeval T p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, add_mul, mul_add, hp, hq]
  | monomial n a =>
    have pow (n : ℕ) : T ^ n * X = X * T ^ n := by
      induction n with
      | zero => rw [pow_zero, one_mul, mul_one]
      | succ n ih => rw [pow_succ, mul_assoc, ← h, ← mul_assoc, ih, mul_assoc]
    rw [aeval_monomial, mul_assoc, pow, Algebra.left_comm]

section Summand
variable (T : End K V) (μ : K[X]) (v : V)

/-- Step 2. The submodule `W` of all `g(T)v`. -/
def W : Submodule K V := LinearMap.range ((LinearMap.applyₗ v).comp (aeval T).toLinearMap)

theorem mem_W {T : End K V} {v x : V} : x ∈ W T v ↔ ∃ g : K[X], aeval T g v = x := Iff.rfl

/-- Step 3. `C` is the set of `x` with `φ(T^i x) = 0` for all `i`. -/
def C (φ : V →ₗ[K] K) : Submodule K V where
  carrier := {x | ∀ i : ℕ, φ ((T ^ i) x) = 0}
  zero_mem' i := by rw [map_zero, map_zero]
  add_mem' hx hy i := by rw [map_add, map_add, hx i, hy i, add_zero]
  smul_mem' c x hx i := by rw [map_smul, map_smul, hx i, smul_zero]

/-- Step 3. `T(C) ⊆ C`. -/
theorem C_stable (φ : V →ₗ[K] K) {x : V} (hx : x ∈ C T φ) : T x ∈ C T φ := fun i => by
  rw [← mul_apply_eq_comp, ← pow_succ]; exact hx (i + 1)

theorem C_poly (φ : V →ₗ[K] K) (g : K[X]) {x : V} (hx : x ∈ C T φ) : aeval T g x ∈ C T φ := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n a =>
    rw [aeval_monomial, mul_apply_eq_comp, algebraMap_end_apply]
    refine (C T φ).smul_mem a ?_
    induction n with
    | zero => exact hx
    | succ n ih => rw [pow_succ', mul_apply_eq_comp]; exact C_stable T φ ih

end Summand

section
variable {T : End K V} {μ : K[X]} {v : V}

/-- Every `g(T)v` is `r(T)v` for the remainder `r` of `g`. -/
theorem remainder (hμ : aeval T μ = 0) (g : K[X]) :
    aeval T (g %ₘ μ) v = aeval T g v := by
  conv_rhs => rw [← modByMonic_add_div g μ]
  rw [map_add, map_mul, hμ, zero_mul, add_zero]

/-- `g(T)v` as a combination of the first vectors. -/
theorem expand {g : K[X]} {k : ℕ} (hg : g.natDegree < k) (x : V) :
    aeval T g x = ∑ i ∈ Finset.range k, g.coeff i • (T ^ i) x := by
  rw [aeval_eq_sum_range' hg, LinearMap.sum_apply]; rfl

/-- Step 2. `v, Tv, …, T^(k-1) v` is a basis of `W`. -/
theorem W_basis (monic : μ.Monic) (hμ : aeval T μ = 0) (k0 : 0 < μ.natDegree)
    (hv : VectorMinimal T v μ) :
    ∃ b : Basis (Fin μ.natDegree) K (W T v), ∀ i, (b i : V) = (T ^ (i : ℕ)) v := by
  have span : Submodule.span K (Set.range fun i : Fin μ.natDegree => (T ^ (i : ℕ)) v) = W T v := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨X ^ (i : ℕ), by simp⟩
    · rintro _ ⟨g, rfl⟩
      change aeval T g v ∈ _
      have small : (g %ₘ μ).natDegree < μ.natDegree :=
        natDegree_modByMonic_lt g monic fun h => by rw [h, natDegree_one] at k0; exact k0.false
      rw [← remainder hμ, expand small]
      exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨⟨i, Finset.mem_range.mp hi⟩, rfl⟩)
  refine ⟨(Basis.span (independent hv)).map (LinearEquiv.ofEq _ _ span), fun i => ?_⟩
  rw [Basis.map_apply, LinearEquiv.coe_ofEq_apply, Basis.span_apply]

/-- Step 3. The functional `φ` with `φ(T^i v) = 0` for `i < k - 1` and `φ(T^(k-1) v) = 1`. -/
theorem functional (hv : VectorMinimal T v μ) :
    ∃ φ : V →ₗ[K] K, ∀ i < μ.natDegree,
      φ ((T ^ i) v) = if i = μ.natDegree - 1 then 1 else 0 := by
  let b := Basis.span (independent hv)
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend
    (b.constr K fun i : Fin μ.natDegree => if (i : ℕ) = μ.natDegree - 1 then (1 : K) else 0)
  refine ⟨φ, fun i hi => ?_⟩
  have h := LinearMap.congr_fun hφ (b ⟨i, hi⟩)
  rw [Basis.constr_basis, LinearMap.comp_apply, Submodule.subtype_apply, Basis.span_apply] at h
  exact h

/-- Step 3. `W ∩ C = 0`: if `g ≠ 0` has the degree `j < k` and the leading coefficient `c`, then
`φ(T^(k-1-j) g(T) v) = c`. -/
theorem disjoint (monic : μ.Monic) (hμ : aeval T μ = 0) (k0 : 0 < μ.natDegree) {φ : V →ₗ[K] K}
    (hφ : ∀ i < μ.natDegree, φ ((T ^ i) v) = if i = μ.natDegree - 1 then 1 else 0) :
    Disjoint (W T v) (C T φ) := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨g₀, rfl⟩ hC
  change aeval T g₀ v ∈ C T φ at hC
  change aeval T g₀ v = 0
  rw [← remainder hμ] at hC ⊢
  have small : (g₀ %ₘ μ).natDegree < μ.natDegree :=
    natDegree_modByMonic_lt g₀ monic fun h => by rw [h, natDegree_one] at k0; exact k0.false
  generalize g₀ %ₘ μ = g at hC small
  by_contra hne
  have g0 : g ≠ 0 := fun h => hne (by rw [h, map_zero, LinearMap.zero_apply])
  have value := hC (μ.natDegree - 1 - g.natDegree)
  rw [expand (Nat.lt_succ_self _), map_sum, map_sum, Finset.sum_range_succ] at value
  simp only [map_smul, ← mul_apply_eq_comp, ← pow_add] at value
  rw [Finset.sum_eq_zero, zero_add, hφ _ (by omega), ite_eq_left (by omega), smul_eq_mul, mul_one]
    at value
  · exact g0 (leadingCoeff_eq_zero.mp value)
  · intro i hi
    have := Finset.mem_range.mp hi
    rw [hφ _ (by omega), ite_eq_right (by omega), smul_zero]

/-- Step 3. The conditions for `i < k` are enough, so `dim C ≥ dim V - k`. -/
theorem dim_C [FiniteDimensional K V] (monic : μ.Monic) (hμ : aeval T μ = 0)
    (k0 : 0 < μ.natDegree) (φ : V →ₗ[K] K) :
    finrank K V ≤ finrank K (C T φ) + μ.natDegree := by
  let ψ : V →ₗ[K] (Fin μ.natDegree → K) := LinearMap.pi fun i => φ.comp (T ^ (i : ℕ))
  have ker : LinearMap.ker ψ ≤ C T φ := by
    intro x hx i
    have h (j : ℕ) (hj : j < μ.natDegree) : φ ((T ^ j) x) = 0 :=
      congrFun (LinearMap.mem_ker.mp hx) ⟨j, hj⟩
    have small : ((X ^ i : K[X]) %ₘ μ).natDegree < μ.natDegree :=
      natDegree_modByMonic_lt _ monic fun h => by rw [h, natDegree_one] at k0; exact k0.false
    have e : (T ^ i) x = aeval T ((X ^ i : K[X]) %ₘ μ) x := by rw [remainder hμ]; simp
    rw [e, expand small, map_sum]
    exact Finset.sum_eq_zero fun j hj => by
      rw [map_smul, h j (Finset.mem_range.mp hj), smul_zero]
  have rank := LinearMap.finrank_range_add_finrank_ker ψ
  have r1 : finrank K (LinearMap.range ψ) ≤ μ.natDegree :=
    (Submodule.finrank_le _).trans (by rw [finrank_fin_fun])
  have r2 := Submodule.finrank_mono ker
  omega

/-- Step 3. `V = W ⊕ C`. -/
theorem summand [FiniteDimensional K V] (monic : μ.Monic) (hμ : aeval T μ = 0)
    (k0 : 0 < μ.natDegree) (hv : VectorMinimal T v μ) {φ : V →ₗ[K] K}
    (hφ : ∀ i < μ.natDegree, φ ((T ^ i) v) = if i = μ.natDegree - 1 then 1 else 0) :
    IsCompl (W T v) (C T φ) := by
  have dis := disjoint monic hμ k0 hφ
  refine ⟨dis, codisjoint_iff.mpr (Submodule.eq_top_of_finrank_eq ?_)⟩
  obtain ⟨b, -⟩ := W_basis monic hμ k0 hv
  have dW : finrank K (W T v) = μ.natDegree := by rw [finrank_eq_card_basis b, Fintype.card_fin]
  have dsum := Submodule.finrank_sup_add_finrank_inf_eq (W T v) (C T φ)
  rw [disjoint_iff.mp dis, finrank_bot] at dsum
  have := dim_C monic hμ k0 φ
  have := Submodule.finrank_le (W T v ⊔ C T φ)
  omega

end

/-- Step 4. If `V` is a module over `R = K[t]/(μ)` with `t` acting as `T`, then `S` is
multiplication by an element of `R`, so it is a polynomial in `T`. -/
theorem polynomial [FiniteDimensional K V] [Nontrivial V] {T S : End K V}
    (h : ∀ X : End K V, X * T = T * X → S * X = X * S) : ∃ p : K[X], S = aeval T p := by
  obtain ⟨μ, hμ, -⟩ := (vector _ rfl T).1
  have monic := hμ.1
  have zero : aeval T μ = 0 := (hμ.2 μ).mpr dvd_rfl
  have k0 : 0 < μ.natDegree := by
    refine Nat.pos_of_ne_zero fun h0 => one_ne_zero (α := End K V) ?_
    rw [← zero, eq_one_of_monic_natDegree_zero monic h0, map_one]
  -- Step 2
  obtain ⟨v, hvm⟩ := ((vector _ rfl T).2.2.2 μ hμ).2.2.1
  have hv (g : K[X]) : aeval T g v = 0 → μ ∣ g :=
    ((((vector _ rfl T).2.2.2 μ hμ).1 v μ hvm).1 g).mp
  -- Step 3
  obtain ⟨φ, hφ⟩ := functional hvm
  have compl := summand monic zero k0 hvm hφ
  -- `V` as a module over `R = K[t]/(μ)`
  let R := K[X] ⧸ Ideal.span {μ}
  let act : R →+* End K V := Ideal.Quotient.lift _ (aeval T).toRingHom fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
    change aeval T (μ * c) = 0
    rw [map_mul, zero, zero_mul]
  let _ : Module R V := Module.compHom V act
  have act_mk (g : K[X]) (x : V) : (Ideal.Quotient.mk (Ideal.span {μ}) g : R) • x = aeval T g x :=
    rfl
  -- the `R`-linear maps are the operators that commute with `T`
  have commute (f : V →ₗ[R] V) (x : V) : S (f x) = f (S x) := by
    let f' : End K V :=
      { toFun := f, map_add' := map_add f
        map_smul' := fun c x => by
          have := map_smul f (Ideal.Quotient.mk (Ideal.span {μ}) (Polynomial.C c)) x
          rw [act_mk, act_mk, aeval_C] at this
          exact this }
    have hf : f' * T = T * f' := LinearMap.ext fun x => by
      have := map_smul f (Ideal.Quotient.mk (Ideal.span {μ}) X) x
      rw [act_mk, act_mk, aeval_X] at this
      exact this
    exact LinearMap.congr_fun (h f' hf) x
  -- the isomorphism `R → W`, and the `R`-linear map `u`
  have inj : Function.Injective fun r : R => r • v := by
    intro r s hrs
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨g', rfl⟩ := Ideal.Quotient.mk_surjective s
    refine Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (hv _ ?_))
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
    exact hrs
  have split (x : V) : ∃ r : R, x - r • v ∈ C T φ := by
    obtain ⟨w, ⟨g, rfl⟩, c, hc, rfl⟩ :=
      Submodule.mem_sup.mp (show x ∈ W T v ⊔ C T φ from compl.sup_eq_top ▸ Submodule.mem_top)
    refine ⟨Ideal.Quotient.mk _ g, ?_⟩
    rw [act_mk]
    change aeval T g v + c - aeval T g v ∈ _
    rwa [add_sub_cancel_left]
  choose u hu using split
  have u_unique (x : V) (r : R) (hr : x - r • v ∈ C T φ) : u x = r := by
    apply inj
    obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (u x - r)
    have inC : (u x - r) • v ∈ C T φ := by
      have := sub_mem hr (hu x)
      rwa [sub_sub_sub_cancel_left, ← sub_smul] at this
    have inW : (u x - r) • v ∈ W T v := ⟨g, by rw [← hg]; rfl⟩
    have := (Submodule.disjoint_def.mp compl.disjoint) _ inW inC
    change u x • v = r • v
    rwa [sub_smul, sub_eq_zero] at this
  let u' : V →ₗ[R] R :=
    { toFun := u
      map_add' := fun x y => u_unique _ _ <| by
        rw [add_smul, add_sub_add_comm]; exact add_mem (hu x) (hu y)
      map_smul' := fun r x => u_unique _ _ <| by
        rw [RingHom.id_apply, smul_eq_mul, mul_smul, ← smul_sub]
        obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective r
        exact C_poly T φ g (hu x) }
  have u_v : u' v = 1 := u_unique _ _ (by rw [one_smul, sub_self]; exact zero_mem _)
  -- mod.scalars.one-module
  obtain ⟨r, hr, -⟩ := OneModule.one_value u' v u_v S.toAddMonoidHom commute
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
  exact ⟨p, LinearMap.ext hr⟩

/-- mod.scalars.double-commutant.proof. `S` commutes with every operator that commutes with `T` if
and only if `S` is a polynomial in `T`. -/
theorem double_commutant [FiniteDimensional K V] (T S : End K V) :
    (∀ X : End K V, X * T = T * X → S * X = X * S) ↔ ∃ p : K[X], S = aeval T p := by
  constructor
  · intro h
    rcases subsingleton_or_nontrivial V with hV | hV
    · exact ⟨0, LinearMap.ext fun x => Subsingleton.elim _ _⟩
    · exact polynomial h
  · rintro ⟨p, rfl⟩ X hX
    exact commutes_poly hX p

end

end Arche.Lessons.Next.N9Scalars.DoubleCommutant
