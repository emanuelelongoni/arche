import Arche.Lessons.Next.N1Near.Squarefree

/-!
# Four claims about looking near each point

Two are true for every commutative ring, two fail over the ring of integers.
-/

namespace Arche.Lessons.Next.N1Near.TrueOrFalse

open LocalizedModule Arche.Lessons.CommutativeRings
open Arche.Lessons.Next.N1Near.Squarefree (ideal mem_compl maximal_eq)

/-- Two fractions with the same denominator are added by their numerators. -/
theorem add_same {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {S : Submonoid R}
    (x y : M) (s : S) : mk x s + mk y s = mk (x + y) s := by
  rw [mk_add_mk, ← smul_add, mk_cancel_common_left]

/-! ## (a) is true -/

/-- Step 1: nilpotent elements can be seen near the maximal ideals. -/
theorem reduced {R : Type*} [CommRing R]
    (h : ∀ (P : Ideal R) [P.IsMaximal], ∀ y : Localization P.primeCompl, IsNilpotent y → y = 0)
    (a : R) (ha : IsNilpotent a) : a = 0 := by
  refine (LocalZero.element R a).mpr fun P _ => ?_
  have hz : algebraMap R (Localization P.primeCompl) a = 0 := h P _ (ha.map _)
  obtain ⟨u, hu⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl _ a).mp hz
  rw [← zero_mk 1, mk_eq]
  exact ⟨u, by simpa [Submonoid.smul_def] using hu⟩

/-! ## (b) is false -/

/-- Step 2: the group of `ring.near.eg-squarefree` has one generator near every maximal ideal. -/
theorem cyclic_near (P : Ideal ℤ) [P.IsMaximal] :
    ∃ x : LocalizedModule P.primeCompl Squarefree.M,
      Submodule.span (Localization P.primeCompl) {x} = ⊤ := by
  obtain ⟨p, hp, rfl⟩ := maximal_eq P
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨Squarefree.gen p, Submodule.eq_top_iff'.mpr fun y => ?_⟩
  obtain ⟨z, hz⟩ := (Squarefree.iso p).surjective y
  exact Submodule.mem_span_singleton.mpr ⟨z, hz⟩

/-! ## (c) is true -/

section Inclusion

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- Step 3: `(N + N')_P = N_P + N'_P`. -/
theorem sum_near (S : Submonoid R) (N N' : Submodule R M) :
    LinearMap.range (map S (N ⊔ N').subtype) =
      LinearMap.range (map S N.subtype) ⊔ LinearMap.range (map S N'.subtype) := by
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    induction y using LocalizedModule.induction_on with | _ m s
    obtain ⟨m, hm⟩ := m
    obtain ⟨n, hn, n', hn', rfl⟩ := Submodule.mem_sup.mp hm
    refine Submodule.mem_sup.mpr ⟨mk n s, ⟨mk ⟨n, hn⟩ s, by rw [map_mk]; rfl⟩,
      mk n' s, ⟨mk ⟨n', hn'⟩ s, by rw [map_mk]; rfl⟩, ?_⟩
    rw [map_mk, add_same]
    rfl
  · refine sup_le ?_ ?_
    · rintro _ ⟨y, rfl⟩
      induction y using LocalizedModule.induction_on with | _ m s
      exact ⟨mk ⟨m, (le_sup_left : N ≤ N ⊔ N') m.2⟩ s, by rw [map_mk, map_mk]; rfl⟩
    · rintro _ ⟨y, rfl⟩
      induction y using LocalizedModule.induction_on with | _ m s
      exact ⟨mk ⟨m, (le_sup_right : N' ≤ N ⊔ N') m.2⟩ s, by rw [map_mk, map_mk]; rfl⟩

/-- Step 3: `N'` and `N + N'` agree near every maximal ideal. -/
theorem inclusion (N N' : Submodule R M) (h : ∀ (P : Ideal R) [P.IsMaximal],
    LinearMap.range (map P.primeCompl N.subtype) ≤ LinearMap.range (map P.primeCompl N'.subtype)) :
    N ≤ N' := by
  have e : N' = N ⊔ N' := (LocalZero.equal _ _).mpr fun P _ => by
    rw [sum_near, sup_eq_right.mpr (h P)]
  exact e ▸ le_sup_left

end Inclusion

/-! ## (d) is false -/

/-- The direct sum of the groups `ℤ/p` over all prime numbers `p`. -/
abbrev Sum : Type := DirectSum Nat.Primes fun p => ZMod p

/-- The summand `ℤ/q` in the direct sum. -/
abbrev inc (q : Nat.Primes) : ZMod q →ₗ[ℤ] Sum := DirectSum.lof ℤ _ (fun p : Nat.Primes => ZMod p) q

theorem infinite : Infinite Sum := by
  have : Infinite Nat.Primes := Nat.Primes.infinite
  refine Infinite.of_injective (fun q : Nat.Primes => inc q 1) fun q r h => ?_
  by_contra hne
  have : Fact (q : ℕ).Prime := ⟨q.2⟩
  have e := congrArg (fun x : Sum => x q) h
  simp only [inc, DirectSum.lof_eq_of] at e
  rw [DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ hne] at e
  exact one_ne_zero e

section Near

variable (p : Nat.Primes)

instance : Fact (p : ℕ).Prime := ⟨p.2⟩

/-- `ℤ/q` disappears in `M_(p)` for `q ≠ p`, because `q` is `0` on it and `q ∉ (p)`. -/
theorem other {q : Nat.Primes} (h : q ≠ p) (z : ZMod q) (s : (ideal p).primeCompl) :
    (mk (inc q z) s : LocalizedModule (ideal p).primeCompl Sum) = 0 := by
  have hq : ((q : ℕ) : ℤ) ∈ (ideal p).primeCompl := mem_compl.mpr fun hd =>
    h (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.2 q.2).mp (Int.natCast_dvd_natCast.mp hd)).symm)
  rw [← zero_mk 1, mk_eq]
  refine ⟨⟨_, hq⟩, ?_⟩
  have kill : ((q : ℕ) : ℤ) • inc q z = 0 := by
    rw [← map_smul, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, map_zero]
  simp only [Submonoid.smul_def, smul_zero, one_smul]
  exact kill

/-- The map `ℤ/p → M_(p)`. -/
noncomputable def toNear : ZMod p →ₗ[ℤ] LocalizedModule (ideal p).primeCompl Sum :=
  (mkLinearMap (ideal p).primeCompl Sum).comp (inc p)

theorem toNear_apply (z : ZMod p) : toNear p z = mk (inc p z) 1 := rfl

/-- A number outside `(p)` is invertible modulo `p`. -/
theorem unit_mod (s : (ideal p).primeCompl) : ((s : ℤ) : ZMod p) ≠ 0 := fun h =>
  mem_compl.mp s.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)

theorem toNear_injective : Function.Injective (toNear p) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  rw [toNear_apply, ← zero_mk 1, mk_eq] at hz
  obtain ⟨u, hu⟩ := hz
  have hu' : inc p ((u : ℤ) • z) = 0 := by
    rw [map_smul]
    simpa [Submonoid.smul_def] using hu
  have : (u : ℤ) • z = 0 := DirectSum.of_injective (β := fun p : Nat.Primes => ZMod p) p
    (hu'.trans (map_zero _).symm)
  rw [zsmul_eq_mul] at this
  exact (mul_eq_zero.mp this).resolve_left (unit_mod p u)

theorem toNear_surjective : Function.Surjective (toNear p) := by
  intro y
  induction y using LocalizedModule.induction_on with | _ m s
  induction m using DirectSum.induction_on with
  | zero => exact ⟨0, by rw [map_zero, zero_mk]⟩
  | of q z =>
    by_cases h : q = p
    · subst h
      refine ⟨((s : ℤ) : ZMod q)⁻¹ * z, ?_⟩
      rw [toNear_apply, mk_eq]
      refine ⟨1, ?_⟩
      have : (s : ℤ) • (((s : ℤ) : ZMod q)⁻¹ * z) = z := by
        rw [zsmul_eq_mul, mul_inv_cancel_left₀ (unit_mod q s)]
      simp only [one_smul]
      change (s : ℤ) • inc q _ = inc q z
      rw [← map_smul, this]
    · exact ⟨0, by rw [map_zero]; exact (other p h z s).symm⟩
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [map_add, ha, hb, add_same]⟩

/-- Step 4: `M_(p) ≅ ℤ/p`. -/
noncomputable def nearIso : ZMod p ≃ₗ[ℤ] LocalizedModule (ideal p).primeCompl Sum :=
  LinearEquiv.ofBijective (toNear p) ⟨toNear_injective p, toNear_surjective p⟩

end Near

theorem finite_near (P : Ideal ℤ) [P.IsMaximal] : Finite (LocalizedModule P.primeCompl Sum) := by
  obtain ⟨p, hp, rfl⟩ := maximal_eq P
  have : NeZero p := ⟨hp.ne_zero⟩
  exact Finite.of_equiv (ZMod p) (nearIso ⟨p, hp⟩).toEquiv

/-- Certifies `x.ring.near.true-or-false.solution`. (a) and (c) are true for every commutative
ring. (b) and (d) are false: over `ℤ`, by the group of `ring.near.eg-squarefree`, which is not even
finitely generated, and by the infinite direct sum of the groups `ℤ/p`, which is `ℤ/p` near `(p)`. -/
theorem solution :
    -- (a)
    (∀ (R : Type*) [CommRing R], (∀ (P : Ideal R) [P.IsMaximal],
      ∀ y : Localization P.primeCompl, IsNilpotent y → y = 0) →
      ∀ a : R, IsNilpotent a → a = 0) ∧
    -- (b)
    ((¬ ∀ (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M],
      (∀ (P : Ideal R) [P.IsMaximal], ∃ x : LocalizedModule P.primeCompl M,
        Submodule.span (Localization P.primeCompl) {x} = ⊤) →
      ∃ x : M, Submodule.span R {x} = ⊤) ∧ ¬ Module.Finite ℤ Squarefree.M) ∧
    -- (c)
    (∀ (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M] (N N' : Submodule R M),
      (∀ (P : Ideal R) [P.IsMaximal], LinearMap.range (map P.primeCompl N.subtype) ≤
        LinearMap.range (map P.primeCompl N'.subtype)) → N ≤ N') ∧
    -- (d)
    ((¬ ∀ (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M],
      (∀ (P : Ideal R) [P.IsMaximal], Finite (LocalizedModule P.primeCompl M)) → Finite M) ∧
      Infinite Sum ∧
      ∀ p : Nat.Primes, Nonempty (ZMod p ≃ₗ[ℤ] LocalizedModule (ideal p).primeCompl Sum)) := by
  refine ⟨fun R _ h a ha => reduced h a ha, ⟨fun h => ?_, Squarefree.not_finite⟩,
    fun R _ M _ _ N N' h => inclusion N N' h, fun h => ?_, infinite, fun p => ⟨nearIso p⟩⟩
  · obtain ⟨x, hx⟩ := h ℤ Squarefree.M fun P _ => cyclic_near P
    exact Squarefree.not_finite ⟨⟨{x}, by rw [Finset.coe_singleton, hx]⟩⟩
  · have := h ℤ Sum fun P _ => finite_near P
    exact not_finite_iff_infinite.mpr infinite this

end Arche.Lessons.Next.N1Near.TrueOrFalse
