import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic

/-! # Primitive elements of finite-dimensional Hopf algebras -/

namespace Arche.Lessons.HopfAlgebras.Primitive

open TensorProduct Coalgebra Polynomial

section CharZero
variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]

/-- From `x = ε(x)1 + x` we get `ε(x) = 0`. -/
lemma counit_primitive {x : H} (hx : comul (R := k) x = x ⊗ₜ[k] 1 + 1 ⊗ₜ[k] x) :
    counit (R := k) x = 0 := by
  have h := congrArg (TensorProduct.lid k H) (rTensor_counit_comul (R := k) x)
  rw [hx] at h
  simp only [map_add, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, Bialgebra.counit_one,
    one_smul] at h
  have h2 := congrArg (counit (R := k)) (add_eq_right.1 h)
  simpa using h2

/-- `Δ(x^m) = ∑ (m choose i) x^i ⊗ x^(m-i)`. -/
lemma comul_primitive_pow {x : H} (hx : comul (R := k) x = x ⊗ₜ[k] 1 + 1 ⊗ₜ[k] x) (m : ℕ) :
    comul (R := k) (x ^ m)
      = ∑ i ∈ Finset.range (m + 1), (m.choose i : k) • ((x ^ i) ⊗ₜ[k] (x ^ (m - i))) := by
  have hc : Commute (x ⊗ₜ[k] (1 : H)) ((1 : H) ⊗ₜ[k] x) := by simp [Commute, SemiconjBy]
  rw [Bialgebra.comul_pow, hx, hc.add_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
    Algebra.TensorProduct.tmul_mul_tmul, one_pow, one_pow, one_mul, mul_one, Algebra.smul_def,
    map_natCast, Nat.cast_comm]

/-- There is a smallest `n` such that `x^n` is a combination of lower powers, and then the lower
powers are independent. -/
lemma smallest [FiniteDimensional k H] (x : H) :
    ∃ n : ℕ, LinearIndependent k (fun i : Fin n => x ^ (i : ℕ)) ∧
      ∃ c : Fin n → k, x ^ n = ∑ i, c i • x ^ (i : ℕ) := by
  classical
  have ind : ∀ n : ℕ, (∀ m < n, x ^ m ∉ Submodule.span k (Set.range fun i : Fin m => x ^ (i : ℕ))) →
      LinearIndependent k (fun i : Fin n => x ^ (i : ℕ)) := by
    intro n
    induction n with
    | zero => intro _; exact linearIndependent_empty_type
    | succ n ih =>
      intro h
      have h1 := linearIndependent_finSnoc.2 ⟨ih fun m hm => h m (by omega), h n (by omega)⟩
      convert h1 using 1
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
  have ex : ∃ n : ℕ, x ^ n ∈ Submodule.span k (Set.range fun i : Fin n => x ^ (i : ℕ)) := by
    by_contra! h
    have := (ind (Module.finrank k H + 1) fun m _ => h m).fintype_card_le_finrank
    simp at this
  refine ⟨Nat.find ex, ind _ fun m hm => Nat.find_min ex hm, ?_⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun k |>.1 (Nat.find_spec ex)
  exact ⟨c, hc.symm⟩

/-- Step 1. In characteristic `0` a primitive element is `0`. -/
theorem primitive_eq_zero [CharZero k] [FiniteDimensional k H] {x : H}
    (hx : comul (R := k) x = x ⊗ₜ[k] 1 + 1 ⊗ₜ[k] x) : x = 0 := by
  by_contra hx0
  have hε := counit_primitive hx
  obtain ⟨n, ind, c, hc⟩ := smallest (k := k) x
  have hone : (1 : H) ≠ 0 := by
    intro h
    exact hx0 (by rw [← mul_one x, h, mul_zero])
  obtain rfl | rfl | hn : n = 0 ∨ n = 1 ∨ 2 ≤ n := by omega
  · exact hone (by simpa using hc)
  · -- `x = c₀ 1` and `c₀ = ε(x) = 0`
    simp only [pow_one, Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero,
      Fin.val_zero, pow_zero] at hc
    have h0 : c 0 = 0 := by
      have := congrArg (counit (R := k)) hc
      simpa [hε] using this.symm
    exact hx0 (by rw [hc, h0, zero_smul])
  · -- the coordinates with respect to `1, x, …, x^(n-1)`, extended to `H`
    have hφ' : ∀ j < n, ∃ φ : H →ₗ[k] k, ∀ i < n, φ (x ^ i) = if i = j then 1 else 0 := by
      intro j hj
      obtain ⟨φ, h⟩ := (((Module.Basis.span ind).coord ⟨j, hj⟩)).exists_extend
      refine ⟨φ, fun i hi => ?_⟩
      have h1 := LinearMap.congr_fun h (Module.Basis.span ind ⟨i, hi⟩)
      rw [LinearMap.comp_apply, Submodule.subtype_apply, Module.Basis.coord_apply,
        Module.Basis.repr_self, Finsupp.single_apply, Module.Basis.span_apply] at h1
      simpa [eq_comm] using h1
    obtain ⟨φ, hφ⟩ := hφ' 1 (by omega)
    obtain ⟨ψ, hψ⟩ := hφ' (n - 1) (by omega)
    -- the coefficient of `x ⊗ x^(n-1)`
    let coeff : H ⊗[k] H →ₗ[k] k := LinearMap.mul' k k ∘ₗ TensorProduct.map φ ψ
    -- on the right side only `x^i ⊗ x^j` with `i + j < n` occur
    have right : ∀ m < n, coeff (comul (x ^ m)) = 0 := by
      intro m hm
      rw [comul_primitive_pow hx, map_sum]
      refine Finset.sum_eq_zero fun i hi => ?_
      have := Finset.mem_range.1 hi
      simp only [coeff, map_smul, LinearMap.comp_apply, TensorProduct.map_tmul,
        LinearMap.mul'_apply, hφ i (by omega), hψ (m - i) (by omega)]
      split_ifs <;> first | omega | simp
    -- on the left side the coefficient is `n`
    have left : coeff (comul (x ^ n)) = n := by
      rw [comul_primitive_pow hx, map_sum, Finset.sum_eq_single_of_mem 1
        (Finset.mem_range.2 (by omega))]
      · simp [coeff, -pow_one, hφ 1 (by omega), hψ (n - 1) (by omega)]
      · intro i hi h1
        have hi := Finset.mem_range.1 hi
        simp only [coeff, map_smul, LinearMap.comp_apply, TensorProduct.map_tmul,
          LinearMap.mul'_apply]
        rcases Nat.eq_zero_or_pos i with rfl | h0
        · rw [hφ 0 (by omega)]; simp
        · rcases Nat.lt_or_ge i n with h2 | h2
          · rw [hφ i h2]; simp [h1]
          · rw [show n - i = 0 by omega, hψ 0 (by omega), ite_eq_right (by omega)]; simp
    rw [hc, map_sum, map_sum] at left
    simp only [map_smul] at left
    rw [Finset.sum_eq_zero fun i _ => by rw [right i i.2, smul_zero]] at left
    have : (n : k) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    exact this left.symm
end CharZero

section CharP
variable (k : Type*) [Field k] (p : ℕ)

/-- The algebra `k[X]/(X^p)`. -/
abbrev Trunc : Type _ := AdjoinRoot (X ^ p : k[X])

/-- The class of `X`. -/
noncomputable abbrev ξ : Trunc k p := AdjoinRoot.root _

lemma ξ_pow : ξ k p ^ p = 0 := by
  simpa using AdjoinRoot.eval₂_root (X ^ p : k[X])

variable {k p} in
/-- An element with the `p`-th power `0` defines a homomorphism on `k[X]/(X^p)`. -/
noncomputable def hom {A : Type*} [CommRing A] [Algebra k A] (a : A) (ha : a ^ p = 0) :
    Trunc k p →ₐ[k] A :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId k A) a (by simp [ha])

variable {k p} in
@[simp] lemma hom_ξ {A : Type*} [CommRing A] [Algebra k A] (a : A) (ha : a ^ p = 0) :
    hom a ha (ξ k p) = a := AdjoinRoot.liftAlgHom_root ..

variable [Fact p.Prime] [CharP k p]

/-- `(X ⊗ 1 + 1 ⊗ X)^p = X^p ⊗ 1 + 1 ⊗ X^p = 0`, since `p` divides the other binomial
coefficients. -/
lemma sum_pow : (ξ k p ⊗ₜ[k] (1 : Trunc k p) + (1 : Trunc k p) ⊗ₜ[k] ξ k p) ^ p = 0 := by
  have hp : p.Prime := Fact.out
  rw [add_pow, Finset.sum_eq_zero]
  intro i hi
  have hi := Finset.mem_range.1 hi
  rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow]
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · simp [ξ_pow]
  · rcases Nat.lt_or_ge i p with h | h
    · obtain ⟨r, hr⟩ := hp.dvd_choose_self h0.ne' h
      have h0 : ((p : ℕ) : Trunc k p ⊗[k] Trunc k p) = 0 := by
        rw [← map_natCast (algebraMap k (Trunc k p ⊗[k] Trunc k p)), CharP.cast_eq_zero, map_zero]
      rw [hr, Nat.cast_mul, h0, zero_mul, mul_zero]
    · obtain rfl : i = p := by omega
      simp [ξ_pow]

/-- `Δ(X) = X ⊗ 1 + 1 ⊗ X`, `ε(X) = 0`, `S(X) = -X`. -/
noncomputable def Δ : Trunc k p →ₐ[k] Trunc k p ⊗[k] Trunc k p := hom _ (sum_pow k p)
noncomputable def ε : Trunc k p →ₐ[k] k := hom 0 (zero_pow (Fact.out : p.Prime).ne_zero)
noncomputable def S : Trunc k p →ₐ[k] Trunc k p :=
  hom (-ξ k p) (by rw [neg_pow, ξ_pow, mul_zero])

/-- The rules for a coalgebra compare homomorphisms of algebras, and for `X` they are clear. -/
noncomputable abbrev bialgebra : Bialgebra k (Trunc k p) :=
  Bialgebra.ofAlgHom (Δ k p) (ε k p)
    (AdjoinRoot.algHom_ext (by
      simp [Δ, TensorProduct.add_tmul, TensorProduct.tmul_add, Algebra.TensorProduct.one_def,
        add_assoc]))
    (AdjoinRoot.algHom_ext (by simp [Δ, ε]))
    (AdjoinRoot.algHom_ext (by simp [Δ, ε]))

/-- So do the rules for the antipode, because `k[X]/(X^p)` is commutative. -/
noncomputable abbrev hopf : HopfAlgebra k (Trunc k p) :=
  letI := bialgebra k p
  HopfAlgebra.ofAlgHom (S k p)
    (AdjoinRoot.algHom_ext (by
      change Algebra.TensorProduct.lift (S k p) (.id k _) (fun _ _ => Commute.all _ _)
        (Δ k p (ξ k p)) = Algebra.ofId k _ (ε k p (ξ k p))
      simp [Δ, ε, S]))
    (AdjoinRoot.algHom_ext (by
      change Algebra.TensorProduct.lift (.id k _) (S k p) (fun _ _ => Commute.all _ _)
        (Δ k p (ξ k p)) = Algebra.ofId k _ (ε k p (ξ k p))
      simp [Δ, ε, S]))
end CharP

/-- **x.ring.hopf.primitive.solution.** (a) In characteristic `0` a Hopf algebra of finite
dimension has no primitive element except `0`. (b) In characteristic `p` the Hopf algebra
`k[X]/(X^p)` has the dimension `p`, and `X ≠ 0` is primitive. -/
theorem primitive :
    (∀ (k H : Type*) [Field k] [CharZero k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
      (x : H), comul (R := k) x = x ⊗ₜ[k] 1 + 1 ⊗ₜ[k] x → x = 0) ∧
    (∀ (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p],
      letI : HopfAlgebra k (AdjoinRoot (X ^ p : k[X])) := hopf k p
      (hopf k p).toAlgebra = AdjoinRoot.instAlgebra _ ∧
        Module.finrank k (AdjoinRoot (X ^ p : k[X])) = p ∧
        (AdjoinRoot.root (X ^ p : k[X])) ≠ 0 ∧
        comul (R := k) (AdjoinRoot.root (X ^ p : k[X]))
          = AdjoinRoot.root (X ^ p : k[X]) ⊗ₜ[k] 1 + 1 ⊗ₜ[k] AdjoinRoot.root (X ^ p : k[X])) := by
  refine ⟨fun k H _ _ _ _ _ x hx => primitive_eq_zero hx, fun k _ p _ _ => ⟨rfl, ?_, ?_, ?_⟩⟩
  · have h := (AdjoinRoot.powerBasis (pow_ne_zero p (X_ne_zero (R := k)))).finrank
    rw [h]; simp
  · intro h
    have hp : p.Prime := Fact.out
    rw [← AdjoinRoot.mk_X, AdjoinRoot.mk_eq_zero] at h
    have := natDegree_le_of_dvd h X_ne_zero
    simp at this
    have := hp.two_le
    omega
  · exact hom_ξ _ (sum_pow k p)

end Arche.Lessons.HopfAlgebras.Primitive
