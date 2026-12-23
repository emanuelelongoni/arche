import Arche.Lessons.Dimension.Shared2

/-!
Graded modules over a polynomial ring: the projections to the parts, the finite dimension of the
parts, and the modules on which all variables act as `0`.
-/

namespace Arche.Lessons.Dimension.GradedModules
open MvPolynomial

-- These instances of Mathlib find that a field is a Noetherian ring by way of its height theorem.
attribute [-instance] IsRegularLocalRing.instOfIsLocalRingOfIsDomainOfIsPrincipalIdealRing
attribute [-instance] instIsRegularRingOfIsDedekindDomain

universe v

/-! ### Graded modules -/

variable {K : Type*} [Field K] {σ : Type*}

/-- The data of a graded module: the projections `π k` to the parts `G k`, and `S_j G_k ⊆ G_{j+k}`,
expressed with monomials. -/
structure Graded {M : Type v} [AddCommGroup M] [Module K M] [Module (MvPolynomial σ K) M]
    (G : ℤ → Submodule K M) where
  π : ℤ → M →ₗ[K] M
  mem : ∀ k m, π k m ∈ G k
  self : ∀ k m, m ∈ G k → π k m = m
  other : ∀ j k m, m ∈ G j → j ≠ k → π k m = 0
  sum : ∀ m, ∃ s : Finset ℤ, m = ∑ k ∈ s, π k m
  mul : ∀ (a : σ →₀ ℕ) k m, m ∈ G k → monomial a (1 : K) • m ∈ G (k + a.degree)

section
variable {M : Type v} [AddCommGroup M] [Module K M] [Module (MvPolynomial σ K) M]
  [IsScalarTower K (MvPolynomial σ K) M] {G : ℤ → Submodule K M}

omit [IsScalarTower K (MvPolynomial σ K) M] in
lemma Graded.π_zero (g : Graded (σ := σ) G) {m : M} {s : Finset ℤ}
    (h : m = ∑ j ∈ s, g.π j m) {k : ℤ} (hk : k ∉ s) : g.π k m = 0 := by
  rw [h, map_sum]
  exact Finset.sum_eq_zero fun j hj => g.other j k _ (g.mem j m) fun e => hk (e ▸ hj)

omit [IsScalarTower K (MvPolynomial σ K) M] in
/-- Multiplication by a monomial shifts the components. -/
lemma Graded.π_mul (g : Graded (σ := σ) G) (a : σ →₀ ℕ) (k : ℤ) (m : M) :
    g.π (k + a.degree) (monomial a (1 : K) • m) = monomial a (1 : K) • g.π k m := by
  obtain ⟨s, hs⟩ := g.sum m
  have : monomial a (1 : K) • m = ∑ j ∈ s, monomial a (1 : K) • g.π j m := by
    rw [← Finset.smul_sum, ← hs]
  rw [this, map_sum]
  by_cases hk : k ∈ s
  · rw [Finset.sum_eq_single_of_mem k hk fun j _ ne =>
      g.other _ _ _ (g.mul a j _ (g.mem j m)) (by simpa using ne)]
    exact g.self _ _ (g.mul a k _ (g.mem k m))
  · rw [g.π_zero hs hk, smul_zero]
    exact Finset.sum_eq_zero fun j hj =>
      g.other _ _ _ (g.mul a j _ (g.mem j m)) (by simpa using fun e : j = k => hk (e ▸ hj))

omit [IsScalarTower K (MvPolynomial σ K) M] in
lemma Graded.π_X (g : Graded (σ := σ) G) (i : σ) (k : ℤ) (m : M) :
    g.π (k + 1) ((X i : MvPolynomial σ K) • m) = (X i : MvPolynomial σ K) • g.π k m := by
  have h := g.π_mul (Finsupp.single i 1) k m
  rwa [Finsupp.degree_single, Nat.cast_one] at h

variable (K σ) in
/-- The multiples of the generators by monomials span the module over `K`. -/
lemma span_monomials {T : Set M} (hT : Submodule.span (MvPolynomial σ K) T = ⊤) :
    Submodule.span K {m : M | ∃ t ∈ T, ∃ a : σ →₀ ℕ, m = monomial a (1 : K) • t} = ⊤ := by
  refine (Submodule.eq_top_iff').mpr fun m => ?_
  have hm : m ∈ Submodule.span (MvPolynomial σ K) T := hT ▸ trivial
  induction hm using Submodule.span_induction with
  | mem t ht => exact Submodule.subset_span ⟨t, ht, 0, by simp⟩
  | zero => exact zero_mem _
  | add _ _ _ _ h h' => exact add_mem h h'
  | smul p m mem h =>
    clear mem
    induction h using Submodule.span_induction with
    | mem m hm =>
      obtain ⟨t, ht, a, rfl⟩ := hm
      induction p using MvPolynomial.induction_on' with
      | monomial b c =>
        rw [← mul_one c, ← smul_eq_mul c, ← smul_monomial, smul_assoc, smul_smul, monomial_mul_monomial, one_mul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, ht, _, rfl⟩)
      | add p q hp hq => rw [add_smul]; exact add_mem hp hq
    | zero => rw [smul_zero]; exact zero_mem _
    | add _ _ _ _ h h' => rw [smul_add]; exact add_mem h h'
    | smul c m _ h => rw [smul_comm]; exact Submodule.smul_mem _ _ h

/-- The parts of a finitely generated graded module have finite dimension. -/
theorem Graded.finite [Finite σ] [Module.Finite (MvPolynomial σ K) M] (g : Graded (σ := σ) G) (k : ℤ) :
    Module.Finite K (G k) := by
  obtain ⟨T, hT⟩ := (Module.Finite.fg_top : (⊤ : Submodule (MvPolynomial σ K) M).FG)
  choose s hs using g.sum
  let F : Set M := ⋃ t ∈ T, ⋃ j ∈ s t, (fun a : σ →₀ ℕ => monomial a (1 : K) • g.π j t) ''
    {a | a.degree ≤ (k - j).toNat}
  have fin : F.Finite := T.finite_toSet.biUnion fun t _ => (s t).finite_toSet.biUnion fun j _ =>
    (Finsupp.finite_of_degree_le _).image _
  have : Module.Finite K (Submodule.span K F) := Module.Finite.span_of_finite K fin
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span K F) fun m hm => ?_
  rw [← g.self k m hm]
  have : m ∈ (Submodule.span K F).comap (g.π k) := by
    refine (span_monomials K σ hT ▸ Submodule.span_le.mpr ?_ :
      (⊤ : Submodule K M) ≤ (Submodule.span K F).comap (g.π k)) trivial
    rintro _ ⟨t, ht, a, rfl⟩
    change g.π k _ ∈ Submodule.span K F
    -- Only the component of `t` in the degree `k - |a|` matters.
    have e := g.π_mul a (k - a.degree) t
    rw [sub_add_cancel] at e
    rw [e]
    by_cases hk : k - a.degree ∈ s t
    · refine Submodule.subset_span (Set.mem_biUnion ht (Set.mem_biUnion hk ⟨a, ?_, rfl⟩))
      simp
    · rw [g.π_zero (hs t) hk, smul_zero]; exact zero_mem _
  exact this

/-- If all variables act as `0`, the module has finite dimension, and `G k = 0` for large `k`. -/
theorem Graded.base [Module.Finite (MvPolynomial σ K) M] (g : Graded (σ := σ) G)
    (zero : ∀ (i : σ) (m : M), (X i : MvPolynomial σ K) • m = 0) : ∃ N : ℤ, ∀ k ≥ N, G k = ⊥ := by
  obtain ⟨T, hT⟩ := (Module.Finite.fg_top : (⊤ : Submodule (MvPolynomial σ K) M).FG)
  choose s hs using g.sum
  obtain ⟨N, hN⟩ := ((T.biUnion s).finite_toSet).bddAbove
  refine ⟨N + 1, fun k hk => (Submodule.eq_bot_iff _).mpr fun m hm => ?_⟩
  rw [← g.self k m hm]
  have : m ∈ (g.π k).ker := by
    refine (span_monomials K σ hT ▸ Submodule.span_le.mpr ?_ : (⊤ : Submodule K M) ≤ (g.π k).ker) trivial
    rintro _ ⟨t, ht, a, rfl⟩
    change g.π k _ = 0
    by_cases ha : a = 0
    · subst ha
      rw [show monomial 0 (1 : K) = (1 : MvPolynomial σ K) from rfl, one_smul]
      refine g.π_zero (hs t) fun mem => ?_
      have : k ≤ N := hN (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨t, ht, mem⟩))
      omega
    · obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp ha
      obtain ⟨b, rfl⟩ := exists_add_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))
      rw [← one_mul (1 : K), ← monomial_mul_monomial, mul_smul]
      change g.π k ((X i : MvPolynomial σ K) • _) = 0
      rw [zero, map_zero]
  exact this

end

end Arche.Lessons.Dimension.GradedModules
