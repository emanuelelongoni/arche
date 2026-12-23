import Arche.Lessons.Dimension.GradedModules

/-!
The dimensions of the parts of a finitely generated graded module over `K[x_1, ..., x_n]` are the
values of a polynomial from some point on.
-/

namespace Arche.Lessons.Dimension.HilbertFunction
open MvPolynomial Shared2 GradedModules

-- These instances of Mathlib find that a field is a Noetherian ring by way of its height theorem.
attribute [-instance] IsRegularLocalRing.instOfIsLocalRingOfIsDomainOfIsPrincipalIdealRing
attribute [-instance] instIsRegularRingOfIsDedekindDomain

universe v

/-! ### The idea -/

/-- Each polynomial `q` of degree less than `c` is a difference `P(X+1) - P(X)`. -/
lemma antidifference (c : ℕ) : ∀ q : Polynomial ℚ, q.degree < c →
    ∃ P : Polynomial ℚ, P.degree < (c + 1 : ℕ) ∧ P.comp (Polynomial.X + 1) - P = q := by
  induction c with
  | zero =>
    intro q hq
    have : q = 0 := Polynomial.degree_eq_bot.mp (by simpa using hq)
    exact ⟨0, by simp, by simp [this]⟩
  | succ c ih =>
    intro q hq
    -- The difference of `a X^(c+1)/(c+1)` has the highest term `a X^c`.
    let b : ℚ := q.coeff c / (c + 1)
    let P₀ : Polynomial ℚ := Polynomial.C b * Polynomial.X ^ (c + 1)
    have hc : (c : ℚ) + 1 ≠ 0 := by positivity
    have coef (n : ℕ) : (P₀.comp (Polynomial.X + 1) - P₀).coeff n =
        b * ((c + 1).choose n - if n = c + 1 then 1 else 0) := by
      simp only [P₀, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp,
        Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_add_one_pow,
        Polynomial.coeff_X_pow]
      ring
    have low : (q - (P₀.comp (Polynomial.X + 1) - P₀)).degree < c := by
      rw [Polynomial.degree_lt_iff_coeff_zero] at hq ⊢
      intro n hn
      rw [Polynomial.coeff_sub, coef]
      obtain rfl | rfl | far : n = c ∨ n = c + 1 ∨ c + 1 < n := by omega
      · simp [b, hc]
      · simp [hq (c + 1) le_rfl]
      · rw [hq n far.le, Nat.choose_eq_zero_of_lt far, ite_eq_right far.ne']; simp
    obtain ⟨P₁, d₁, h₁⟩ := ih _ low
    refine ⟨P₀ + P₁, ?_, ?_⟩
    · refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast Nat.lt_succ_self _)
      · exact d₁.trans (by exact_mod_cast Nat.lt_succ_self _)
    · rw [Polynomial.add_comp, add_sub_add_comm, h₁]
      ring

/-- If `f(k+1) - f(k)` is a polynomial in `k` for large `k`, then `f(k)` is one, with a degree that
is larger by at most one. -/
lemma polynomial_of_difference {c : ℕ} {f : ℤ → ℚ} {q : Polynomial ℚ} (hq : q.degree < c) {N : ℤ}
    (h : ∀ k ≥ N, f (k + 1) - f k = q.eval (k : ℚ)) :
    ∃ p : Polynomial ℚ, p.degree < (c + 1 : ℕ) ∧ ∃ N : ℤ, ∀ k ≥ N, f k = p.eval (k : ℚ) := by
  obtain ⟨P, hP, rfl⟩ := antidifference c q hq
  refine ⟨P + Polynomial.C (f N - P.eval (N : ℚ)), ?_, N, fun k hk => ?_⟩
  · refine (Polynomial.degree_add_le _ _).trans_lt (max_lt hP ?_)
    exact Polynomial.degree_C_le.trans_lt (by exact_mod_cast Nat.succ_pos c)
  · obtain ⟨j, rfl⟩ := Int.exists_add_of_le hk
    clear hk
    induction j with
    | zero => simp
    | succ j ih =>
      have := h (N + j) (by omega)
      rw [show N + ((j + 1 : ℕ) : ℤ) = N + j + 1 by push_cast; ring]
      simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_one, Polynomial.eval_C] at this ih ⊢
      rw [Int.cast_add (N + j) 1, Int.cast_one]
      linarith

variable {K : Type*} [Field K] {σ : Type*}

/-! ### The kernel and the cokernel of a variable -/

section
variable {M : Type v} [AddCommGroup M] [Module K M] [Module (MvPolynomial σ K) M]
  [IsScalarTower K (MvPolynomial σ K) M] {G : ℤ → Submodule K M}

/-- The kernel of the multiplication by `x_i`. -/
noncomputable abbrev ker (M : Type v) [AddCommGroup M] [Module (MvPolynomial σ K) M] (i : σ) :
    Submodule (MvPolynomial σ K) M := (LinearMap.lsmul (MvPolynomial σ K) M (X i)).ker

/-- The image of the multiplication by `x_i`. -/
noncomputable abbrev im (M : Type v) [AddCommGroup M] [Module (MvPolynomial σ K) M] (i : σ) :
    Submodule (MvPolynomial σ K) M := (LinearMap.lsmul (MvPolynomial σ K) M (X i)).range

/-- The kernel `N` is graded. -/
noncomputable def kernel (g : Graded (σ := σ) G) (i : σ) :
    Graded (σ := σ) fun k => (G k).comap ((ker (K := K) M i).subtype.restrictScalars K) where
  π k := (g.π k).restrict (p := (ker (K := K) M i).restrictScalars K)
    (q := (ker (K := K) M i).restrictScalars K) fun m hm => by
      have hm : (X i : MvPolynomial σ K) • m = 0 := hm
      change (X i : MvPolynomial σ K) • g.π k m = 0
      rw [← g.π_X, hm, map_zero]
  mem k m := g.mem k m
  self k m hm := Subtype.ext (g.self k m hm)
  other j k m hm ne := Subtype.ext (g.other j k m hm ne)
  sum m := by
    obtain ⟨s, hs⟩ := g.sum m
    refine ⟨s, Subtype.ext ?_⟩
    rw [Submodule.coe_sum]
    exact hs
  mul a k m hm := g.mul a k m hm

/-- The quotient by a submodule that contains the components of its elements is graded. -/
noncomputable def quotient (g : Graded (σ := σ) G) (W : Submodule (MvPolynomial σ K) M)
    (hW : ∀ k, ∀ m ∈ W, g.π k m ∈ W) :
    Graded (σ := σ) fun k => (G k).map (W.mkQ.restrictScalars K) where
  π k := (Submodule.Quotient.restrictScalarsEquiv K W).toLinearMap ∘ₗ
    Submodule.mapQ (W.restrictScalars K) (W.restrictScalars K) (g.π k) (fun m hm => hW k m hm) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv K W).symm.toLinearMap
  mem k m := by
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    exact ⟨g.π k m, g.mem k m, rfl⟩
  self k m := by
    rintro ⟨m, hm, rfl⟩
    exact congrArg (Submodule.Quotient.mk (p := W)) (g.self k m hm)
  other j k m := by
    rintro ⟨m, hm, rfl⟩ ne
    exact congrArg (Submodule.Quotient.mk (p := W)) (g.other j k m hm ne)
  sum m := by
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    obtain ⟨s, hs⟩ := g.sum m
    refine ⟨s, (congrArg W.mkQ hs).trans ?_⟩
    rw [map_sum]
    rfl
  mul a k m := by
    rintro ⟨m, hm, rfl⟩
    exact ⟨_, g.mul a k m hm, rfl⟩

/-- The cokernel `L` is graded. -/
noncomputable def cokernel (g : Graded (σ := σ) G) (i : σ) :
    Graded (σ := σ) fun k => (G k).map ((im (K := K) M i).mkQ.restrictScalars K) :=
  quotient g (im (K := K) M i) (by
    rintro k _ ⟨m, rfl⟩
    refine ⟨g.π (k - 1) m, ?_⟩
    change (X i : MvPolynomial σ K) • _ = g.π k ((X i : MvPolynomial σ K) • m)
    rw [← g.π_X, sub_add_cancel])

/-- The exact sequence `0 → N_k → M_k → M_{k+1} → L_{k+1} → 0`. -/
lemma exact_sequence [Finite σ] [Module.Finite (MvPolynomial σ K) M] (g : Graded (σ := σ) G) (i : σ)
    (k : ℤ) : (Module.finrank K (G (k + 1)) : ℚ) - Module.finrank K (G k) =
      Module.finrank K ((G (k + 1)).map ((im (K := K) M i).mkQ.restrictScalars K)) -
      Module.finrank K ((G k).comap ((ker (K := K) M i).subtype.restrictScalars K)) := by
  have := g.finite
  let x : M →ₗ[K] M := (LinearMap.lsmul (MvPolynomial σ K) M (X i)).restrictScalars K
  have h₁ := finrank_map_add x (G k)
  have h₂ := finrank_map_add ((im (K := K) M i).mkQ.restrictScalars K) (G (k + 1))
  have e₁ : Module.finrank K ((G k).comap ((ker (K := K) M i).subtype.restrictScalars K)) =
      Module.finrank K ↥(G k ⊓ x.ker) := by
    have inj : Function.Injective ((ker (K := K) M i).subtype.restrictScalars K) :=
      Subtype.val_injective
    have : ((G k).comap ((ker (K := K) M i).subtype.restrictScalars K)).map
        ((ker (K := K) M i).subtype.restrictScalars K) = G k ⊓ x.ker := by
      ext m
      constructor
      · rintro ⟨m, hm, rfl⟩
        exact ⟨hm, m.2⟩
      · rintro ⟨hm, h0⟩
        exact ⟨⟨m, h0⟩, hm, rfl⟩
    rw [(Submodule.equivMapOfInjective _ inj _).finrank_eq, this]
  -- `x M ∩ M_{k+1} = x M_k`.
  have e₂ : G (k + 1) ⊓ ((im (K := K) M i).mkQ.restrictScalars K).ker = (G k).map x := by
    ext m
    constructor
    · rintro ⟨hm, h0⟩
      obtain ⟨n, rfl⟩ := (Submodule.Quotient.mk_eq_zero _).mp h0
      refine ⟨g.π k n, g.mem k n, ?_⟩
      exact (g.π_X i k n).symm.trans (g.self _ _ hm)
    · rintro ⟨n, hn, rfl⟩
      refine ⟨?_, (Submodule.Quotient.mk_eq_zero _).mpr ⟨n, rfl⟩⟩
      have := g.mul (Finsupp.single i 1) k n hn
      rwa [Finsupp.degree_single, Nat.cast_one] at this
  rw [e₂] at h₂
  rw [e₁, ← h₁, ← h₂]
  push_cast
  ring

end

/-- ring.dimension.hilbert.proof, Step 1, by induction on the number of the variables that do not act
as `0`. -/
theorem polynomial_of_graded [Finite σ] (s : Finset σ) : ∀ {M : Type v} [AddCommGroup M] [Module K M]
    [Module (MvPolynomial σ K) M] [IsScalarTower K (MvPolynomial σ K) M]
    [Module.Finite (MvPolynomial σ K) M] {G : ℤ → Submodule K M} (_ : Graded (σ := σ) G),
    (∀ i ∉ s, ∀ m : M, (X i : MvPolynomial σ K) • m = 0) →
    ∃ p : Polynomial ℚ, p.degree < s.card ∧
      ∃ N : ℤ, ∀ k ≥ N, (Module.finrank K (G k) : ℚ) = p.eval (k : ℚ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro M _ _ _ _ _ G g zero
    obtain ⟨N, hN⟩ := g.base fun i => zero i (by simp)
    exact ⟨0, by simp, N, fun k hk => by rw [hN k hk]; simp⟩
  | insert i s hi ih =>
    intro M _ _ _ _ _ G g zero
    -- The variable `x_i` acts as `0` on the kernel and on the cokernel.
    obtain ⟨pN, dN, N₁, hN⟩ := ih (kernel g i) fun j hj m => Subtype.ext (by
      by_cases e : j = i
      · exact e ▸ m.2
      · exact zero j (by simp [e, hj]) m)
    obtain ⟨pL, dL, N₂, hL⟩ := ih (cokernel g i) fun j hj m => by
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ m
      refine (Submodule.Quotient.mk_eq_zero (im (K := K) M i)).mpr ?_
      by_cases e : j = i
      · exact e ▸ ⟨m, rfl⟩
      · change (X j : MvPolynomial σ K) • m ∈ _
        rw [zero j (by simp [e, hj]) m]
        exact zero_mem _
    rw [Finset.card_insert_of_notMem hi]
    refine polynomial_of_difference (q := pL.comp (Polynomial.X + 1) - pN) (N := max N₁ N₂) ?_ ?_
    · refine (Polynomial.degree_sub_le _ _).trans_lt (max_lt ?_ dN)
      rw [← Polynomial.C_1, ← Polynomial.taylor_apply, Polynomial.degree_taylor]
      exact dL
    · intro k hk
      rw [exact_sequence g i k, hL (k + 1) (by omega), hN k (by omega)]
      simp

/-- The projections of a decomposition into a direct sum. -/
noncomputable def ofInternal {M : Type v} [AddCommGroup M] [Module K M] [Module (MvPolynomial σ K) M]
    {G : ℤ → Submodule K M} (int : DirectSum.IsInternal G)
    (mul : ∀ (j : ℕ) (k : ℤ) (p : MvPolynomial σ K) (m : M), p.IsHomogeneous j → m ∈ G k →
      p • m ∈ G (j + k)) : Graded (σ := σ) G :=
  letI := int.chooseDecomposition
  { π := fun k => (G k).subtype ∘ₗ DirectSum.component K ℤ (fun k => G k) k ∘ₗ
      (DirectSum.decomposeLinearEquiv G).toLinearMap
    mem := fun k m => (DirectSum.decompose G m k).2
    self := fun k m hm => DirectSum.decompose_of_mem_same G hm
    other := fun j k m hm ne => DirectSum.decompose_of_mem_ne G hm ne
    sum := fun m => by classical exact ⟨_, (DirectSum.sum_support_decompose G m).symm⟩
    mul := fun a k m hm => by
      rw [add_comm]
      exact mul _ k _ m (isHomogeneous_monomial 1 rfl) hm }

/-- ring.dimension.hilbert.proof, Step 1: part (a). -/
theorem hilbert_function {n : ℕ} {M : Type v} [AddCommGroup M] [Module K M]
    [Module (MvPolynomial (Fin n) K) M] [IsScalarTower K (MvPolynomial (Fin n) K) M]
    [Module.Finite (MvPolynomial (Fin n) K) M] (G : ℤ → Submodule K M) (int : DirectSum.IsInternal G)
    (mul : ∀ (j : ℕ) (k : ℤ) (p : MvPolynomial (Fin n) K) (m : M), p.IsHomogeneous j → m ∈ G k →
      p • m ∈ G (j + k)) :
    (∀ k, Module.Finite K (G k)) ∧ ∃ p : Polynomial ℚ, p.degree < n ∧
      ∃ N : ℤ, ∀ k ≥ N, (Module.finrank K (G k) : ℚ) = p.eval (k : ℚ) := by
  have g := ofInternal int mul
  refine ⟨g.finite, ?_⟩
  have := polynomial_of_graded Finset.univ g fun i hi => (hi (Finset.mem_univ i)).elim
  rwa [Finset.card_univ, Fintype.card_fin] at this

end Arche.Lessons.Dimension.HilbertFunction
