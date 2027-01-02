import Arche.Lessons.Next.N3Adjoin.Prices
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# One island or two

The rings of all roots of `X³ - 2` and `X³ - 3X + 1` over `ℚ`, and of `X³` over any field.
-/

namespace Arche.Lessons.Next.N3Adjoin.PriceList

open Polynomial Module IntermediateField AllRoots AllRootsField

/-! ## A field: `X³ - 2` -/

section OneField

/-- The splitting field is `ℚ(∛2, ω)`, of degree `6`, and `A` has one maximal ideal. -/
theorem one_degree : adjoin ℚ ((X ^ 3 - C 2 : ℚ[X]).rootSet ℂ) = ℚ⟮Prices.c 3, Prices.ζ 3⟯ ∧
    finrank ℚ ℚ⟮Prices.c 3, Prices.ζ 3⟯ = 6 ∧
    Nat.card (MaximalSpectrum (RootRing (X ^ 3 - C 2 : ℚ[X]) 3)) = 1 :=
  ⟨Prices.field_eq Nat.prime_three, Prices.degree_field Nat.prime_three,
    (Prices.partB Nat.prime_three (SplittingField (X ^ 3 - C 2 : ℚ[X]))).1⟩

/-- So `A` is a field: it is a product of one copy of the splitting field. -/
theorem one_isField : IsField (RootRing (X ^ 3 - C 2 : ℚ[X]) 3) := by
  obtain ⟨e⟩ : Nonempty (RootRing (X ^ 3 - C 2 : ℚ[X]) 3 ≃ₐ[ℚ]
      (Fin 1 → SplittingField (X ^ 3 - C 2 : ℚ[X]))) :=
    (Prices.partB Nat.prime_three (SplittingField (X ^ 3 - C 2 : ℚ[X]))).2
  let u : (Fin 1 → SplittingField (X ^ 3 - C 2 : ℚ[X])) ≃+*
      SplittingField (X ^ 3 - C 2 : ℚ[X]) :=
    { toFun := fun g => g 0
      invFun := fun a _ => a
      left_inv := fun g => _root_.funext fun i => congrArg g (Subsingleton.elim _ _)
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  exact (e.toRingEquiv.trans u).toMulEquiv.isField (Field.toIsField _)

/-- So every equation between the three roots with rational coefficients follows from the equations
that say that they are the roots of `f`. -/
theorem one_equations {S : Type*} [Field S] [Algebra ℚ S] {s : Fin 3 → S}
    (hs : IsList (X ^ 3 - C 2 : ℚ[X]) s) (p : MvPolynomial (Fin 3) ℚ) :
    MvPolynomial.aeval s p = 0 ↔ p ∈ equations (X ^ 3 - C 2 : ℚ[X]) 3 := by
  refine ⟨fun h => ?_, (kills_iff s).mpr hs p⟩
  let φ := (maps _ 3 S).symm ⟨s, hs⟩
  let _ := one_isField.toField
  have hφ : φ (Ideal.Quotient.mk _ p) = 0 := h
  exact Ideal.Quotient.eq_zero_iff_mem.mp
    ((map_eq_zero_iff φ.toRingHom φ.toRingHom.injective).mp hφ)

end OneField

/-! ## Two fields: `X³ - 3X + 1` -/

section TwoFields

/-- `g = X³ - 3X + 1`. -/
noncomputable def g : ℚ[X] := X ^ 3 - 3 * X + 1

theorem g_natDegree : g.natDegree = 3 := by unfold g; compute_degree!

theorem g_monic : g.Monic := by
  rw [Monic, leadingCoeff, g_natDegree, g]
  simp [coeff_X, coeff_one, coeff_ofNat_mul, coeff_X_pow]

theorem g_values : eval 1 g = -1 ∧ eval (-1) g = 3 := by
  constructor <;> norm_num [g]

/-- Only `1` and `-1` are possible, so `g` has no rational root. -/
theorem g_no_root (q : ℚ) : eval q g ≠ 0 := by
  intro h
  have hm : (X ^ 3 - C 3 * X + C 1 : ℤ[X]).Monic := by monicity!
  obtain ⟨r, rfl, hr⟩ := exists_integer_of_is_root_of_monic (K := ℚ) hm (r := q)
    (by simpa [g, map_ofNat] using h)
  have hr' : r ∣ 1 := by simpa using hr
  rcases Int.isUnit_iff.1 (isUnit_of_dvd_one hr') with rfl | rfl
  · have := g_values.1
    simp only [algebraMap_int_eq, eq_intCast, Int.cast_one] at h
    linarith
  · have := g_values.2
    simp only [algebraMap_int_eq, eq_intCast, Int.cast_neg, Int.cast_one] at h
    linarith

theorem g_irreducible : Irreducible g := by
  rw [g_monic.irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [g_natDegree]; norm_num)
    g_natDegree.le, Multiset.eq_zero_iff_forall_notMem]
  exact fun x hx => g_no_root x (isRoot_of_mem_roots hx)

theorem g_identity : (X ^ 2 - 2 : ℚ[X]) ^ 3 - 3 * (X ^ 2 - 2) + 1 =
    (X ^ 3 - 3 * X + 1) * (X ^ 3 - 3 * X - 1) := by ring

variable {L : Type*} [Field L] [Algebra ℚ L]

theorem aeval_g (x : L) : aeval x g = x ^ 3 - 3 * x + 1 := by simp [g, map_ofNat]

/-- If `x` is a root, so is `x² - 2`. -/
theorem g_next {x : L} (hx : aeval x g = 0) : aeval (x ^ 2 - 2) g = 0 := by
  have h := congrArg (aeval x) g_identity
  rw [aeval_g] at hx ⊢
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_one,
    map_ofNat (aeval x : ℚ[X] →ₐ[ℚ] L)] at h
  rw [h, hx, zero_mul]

/-- And `x² - 2 ≠ x`, since `X² - X - 2` has the rational roots `2` and `-1`. -/
theorem g_not_fixed {x : L} (hx : aeval x g = 0) : x ^ 2 - 2 ≠ x := by
  intro h
  have : CharZero L := algebraRat.charZero L
  have h' : (x - 2) * (x + 1) = 0 := by linear_combination h
  rw [aeval_g] at hx
  rcases mul_eq_zero.mp h' with h | h
  · rw [sub_eq_zero.mp h] at hx
    norm_num at hx
  · rw [eq_neg_of_add_eq_zero_left h] at hx
    norm_num at hx

/-- The sum of the three roots is `0`. -/
theorem g_sum {s : Fin 3 → L} (hs : IsList g s) : s 0 + s 1 + s 2 = 0 := by
  have : CharZero L := algebraRat.charZero L
  have h (t : L) : t ^ 3 - 3 * t + 1 = (t - s 0) * (t - s 1) * (t - s 2) := by
    rw [← aeval_g, aeval_def, ← eval_map, hs, eval_prod, Fin.prod_univ_three]
    simp
  have h2 : (2 : L) * (s 0 + s 1 + s 2) = 0 := by
    linear_combination h 1 + h (-1) - 2 * h 0
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

theorem g_root {s : Fin 3 → L} (hs : IsList g s) (i : Fin 3) : aeval (s i) g = 0 := first_isRoot hs i

/-- The second or the third root is `x² - 2`. -/
theorem g_or {s : Fin 3 → L} (hs : IsList g s) : s 1 = s 0 ^ 2 - 2 ∨ s 2 = s 0 ^ 2 - 2 := by
  have h : s 0 ^ 2 - 2 ∈ g.rootSet L := (mem_rootSet_of_ne g_monic.ne_zero).mpr (g_next (g_root hs 0))
  rw [isList_rootSet g_monic hs] at h
  obtain ⟨i, hi⟩ := h
  fin_cases i
  · exact absurd hi.symm (g_not_fixed (g_root hs 0))
  · exact Or.inl hi
  · exact Or.inr hi

variable [IsSplittingField ℚ L g]

theorem g_ncard : (g.rootSet L).ncard = 3 := by
  rw [Prices.ncard_roots g_irreducible.separable, g_natDegree]

/-- `ℚ(x)` contains two roots, and then the third. So the splitting field has the degree `3`. -/
theorem g_degree : finrank ℚ L = 3 := by
  obtain ⟨s, hs⟩ := exists_isList g_monic g_natDegree (IsSplittingField.splits L g)
  have h0 : s 0 ∈ ℚ⟮s 0⟯ := mem_adjoin_simple_self ℚ _
  have hy : s 0 ^ 2 - 2 ∈ ℚ⟮s 0⟯ := sub_mem (pow_mem h0 2) (ofNat_mem _ 2)
  have h12 : s 1 ∈ ℚ⟮s 0⟯ ∧ s 2 ∈ ℚ⟮s 0⟯ := by
    rcases g_or hs with h | h
    · refine ⟨h ▸ hy, ?_⟩
      rw [show s 2 = -s 0 - s 1 by linear_combination g_sum hs, h]
      exact sub_mem (neg_mem h0) hy
    · refine ⟨?_, h ▸ hy⟩
      rw [show s 1 = -s 0 - s 2 by linear_combination g_sum hs, h]
      exact sub_mem (neg_mem h0) hy
  have htop : ℚ⟮s 0⟯ = ⊤ := by
    rw [eq_top_iff, ← (isSplittingField_iff_intermediateField.mp ‹IsSplittingField ℚ L g›).2,
      adjoin_le_iff, isList_rootSet g_monic hs]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    exacts [h0, h12.1, h12.2]
  have hi : IsIntegral ℚ (s 0) := ⟨g, g_monic, g_root hs 0⟩
  rw [← finrank_top', ← htop, adjoin.finrank hi,
    ← minpoly.eq_of_irreducible_of_monic g_irreducible (g_root hs 0) g_monic, g_natDegree]

/-- The maps with a given kernel are as many as the automorphisms: three. -/
theorem g_group (φ : RootRing g 3 →ₐ[ℚ] L) :
    Nat.card {ψ : RootRing g 3 →ₐ[ℚ] L //
      RingHom.ker (ψ : RootRing g 3 →+* L) = RingHom.ker (φ : RootRing g 3 →+* L)} = 3 := by
  have h1 : (1 : ℕ) ≤ 3 := by norm_num
  let e : (L ≃ₐ[ℚ] L) → {ψ : RootRing g 3 →ₐ[ℚ] L //
      RingHom.ker (ψ : RootRing g 3 →+* L) = RingHom.ker (φ : RootRing g 3 →+* L)} := fun σ =>
    ⟨σ.toAlgHom.comp φ, by ext a; exact map_eq_zero_iff σ σ.injective (x := φ a)⟩
  have he : Function.Bijective e := by
    constructor
    · intro σ τ h
      obtain ⟨ρ, -, hρ⟩ := same_kernel g_monic g_natDegree h1 φ (e σ).1 (e σ).2.symm
      rw [hρ σ rfl, hρ τ (congrArg Subtype.val h)]
    · intro ψ
      obtain ⟨σ, hσ, -⟩ := same_kernel g_monic g_natDegree h1 φ ψ.1 ψ.2.symm
      exact ⟨σ, Subtype.ext hσ.symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective e he),
    (AllRootsField.partC (L := L) g_monic g_natDegree h1 g_ncard).2.2.2, g_degree]

/-- `A` is a product of two fields of degree `3`. The six numberings form two groups of three, one for
each maximal ideal: in one group `x₂ = x₁² - 2`, in the other `x₃ = x₁² - 2`. -/
theorem two_groups (L : Type*) [Field L] [Algebra ℚ L] [IsSplittingField ℚ L g] :
    Nonempty (RootRing g 3 ≃ₐ[ℚ] (Fin 2 → L)) ∧ Nat.card (RootRing g 3 →ₐ[ℚ] L) = 6 ∧
    ∃ M₁ M₂ : MaximalSpectrum (RootRing g 3), M₁ ≠ M₂ ∧ (∀ M, M = M₁ ∨ M = M₂) ∧
      letter g 3 1 - (letter g 3 0 ^ 2 - 2) ∈ M₁.asIdeal ∧
      letter g 3 2 - (letter g 3 0 ^ 2 - 2) ∈ M₂.asIdeal ∧
      (∀ φ : RootRing g 3 →ₐ[ℚ] L,
        (RingHom.ker (φ : RootRing g 3 →+* L) = M₁.asIdeal ↔
          φ (letter g 3 1) = φ (letter g 3 0) ^ 2 - 2) ∧
        (RingHom.ker (φ : RootRing g 3 →+* L) = M₂.asIdeal ↔
          φ (letter g 3 2) = φ (letter g 3 0) ^ 2 - 2)) ∧
      Nat.card {φ : RootRing g 3 →ₐ[ℚ] L // φ (letter g 3 1) = φ (letter g 3 0) ^ 2 - 2} = 3 ∧
      Nat.card {φ : RootRing g 3 →ₐ[ℚ] L // φ (letter g 3 2) = φ (letter g 3 0) ^ 2 - 2} = 3 := by
  have h1 : (1 : ℕ) ≤ 3 := by norm_num
  obtain ⟨hcard, hprod⟩ := Prices.pieces (L := L) (r := 2) g_monic g_natDegree h1
    g_irreducible.separable (by rw [g_degree]; rfl)
  -- the two equations, as elements of a kernel
  have mem (φ : RootRing g 3 →ₐ[ℚ] L) (i : Fin 3) :
      letter g 3 i - (letter g 3 0 ^ 2 - 2) ∈ RingHom.ker (φ : RootRing g 3 →+* L) ↔
        φ (letter g 3 i) = φ (letter g 3 0) ^ 2 - 2 := by
    rw [RingHom.mem_ker]
    change φ _ = 0 ↔ _
    rw [map_sub, map_sub, map_pow, map_ofNat φ 2, sub_eq_zero]
  have hor (φ : RootRing g 3 →ₐ[ℚ] L) := g_or (isList_letter.map φ)
  have hnot (φ : RootRing g 3 →ₐ[ℚ] L) (h : φ (letter g 3 1) = φ (letter g 3 0) ^ 2 - 2)
      (h' : φ (letter g 3 2) = φ (letter g 3 0) ^ 2 - 2) : False :=
    absurd (isList_injective g_monic g_ncard (isList_letter.map φ) (h.trans h'.symm)) (by decide)
  -- a numbering in each group: exchange the last two roots
  have ex : ∃ φ ψ : RootRing g 3 →ₐ[ℚ] L, φ (letter g 3 1) = φ (letter g 3 0) ^ 2 - 2 ∧
      ψ (letter g 3 2) = ψ (letter g 3 0) ^ 2 - 2 := by
    obtain ⟨s, hs⟩ := exists_isList (L := L) g_monic g_natDegree (IsSplittingField.splits L g)
    let φ := (maps g 3 L).symm ⟨s, hs⟩
    have e1 : act g (Equiv.swap (1 : Fin 3) 2) (letter g 3 1) = letter g 3 2 := by simp
    have e2 : act g (Equiv.swap (1 : Fin 3) 2) (letter g 3 2) = letter g 3 1 := by simp
    have e0 : act g (Equiv.swap (1 : Fin 3) 2) (letter g 3 0) = letter g 3 0 := by
      rw [act_letter, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
    let ψ : RootRing g 3 →ₐ[ℚ] L := φ.comp (act g (Equiv.swap (1 : Fin 3) 2)).toAlgHom
    have p1 : ψ (letter g 3 1) = φ (letter g 3 2) := congrArg φ e1
    have p2 : ψ (letter g 3 2) = φ (letter g 3 1) := congrArg φ e2
    have p0 : ψ (letter g 3 0) = φ (letter g 3 0) := congrArg φ e0
    rcases hor φ with h | h
    · exact ⟨φ, ψ, h, by rw [p2, p0]; exact h⟩
    · exact ⟨ψ, φ, by rw [p1, p0]; exact h, h⟩
  obtain ⟨φ₁, φ₂, hφ₁, hφ₂⟩ := ex
  let M₁ : MaximalSpectrum (RootRing g 3) := ⟨_, ker_maximal g_monic g_natDegree h1 φ₁⟩
  let M₂ : MaximalSpectrum (RootRing g 3) := ⟨_, ker_maximal g_monic g_natDegree h1 φ₂⟩
  have hne : M₁ ≠ M₂ := fun h => by
    have h' : RingHom.ker (φ₁ : RootRing g 3 →+* L) = RingHom.ker (φ₂ : RootRing g 3 →+* L) :=
      congrArg MaximalSpectrum.asIdeal h
    exact hnot φ₁ hφ₁ ((mem φ₁ 2).mp (by rw [h']; exact (mem φ₂ 2).mpr hφ₂))
  have hall (M) : M = M₁ ∨ M = M₂ := by
    by_contra hc
    rw [not_or] at hc
    obtain ⟨y, -, hy⟩ := (Nat.card_eq_two_iff' M₁).mp hcard
    exact hc.2 ((hy M hc.1).trans (hy M₂ hne.symm).symm)
  have hk (φ : RootRing g 3 →ₐ[ℚ] L) :
      (RingHom.ker (φ : RootRing g 3 →+* L) = M₁.asIdeal ↔
        φ (letter g 3 1) = φ (letter g 3 0) ^ 2 - 2) ∧
      (RingHom.ker (φ : RootRing g 3 →+* L) = M₂.asIdeal ↔
        φ (letter g 3 2) = φ (letter g 3 0) ^ 2 - 2) := by
    have i1 (h : RingHom.ker (φ : RootRing g 3 →+* L) = M₁.asIdeal) :
        φ (letter g 3 1) = φ (letter g 3 0) ^ 2 - 2 := (mem φ 1).mp (h ▸ (mem φ₁ 1).mpr hφ₁)
    have i2 (h : RingHom.ker (φ : RootRing g 3 →+* L) = M₂.asIdeal) :
        φ (letter g 3 2) = φ (letter g 3 0) ^ 2 - 2 := (mem φ 2).mp (h ▸ (mem φ₂ 2).mpr hφ₂)
    have := (hall ⟨_, ker_maximal g_monic g_natDegree h1 φ⟩).imp
      (congrArg MaximalSpectrum.asIdeal) (congrArg MaximalSpectrum.asIdeal)
    exact ⟨⟨i1, fun h => this.resolve_right fun h' => hnot φ h (i2 h')⟩,
      ⟨i2, fun h => this.resolve_left fun h' => hnot φ (i1 h') h⟩⟩
  refine ⟨hprod, card_maps g_monic g_natDegree g_ncard, M₁, M₂, hne, hall, (mem φ₁ 1).mpr hφ₁,
    (mem φ₂ 2).mpr hφ₂, hk, ?_, ?_⟩
  · exact (Nat.card_congr (Equiv.subtypeEquivRight fun φ => (hk φ).1.symm)).trans
      (g_group φ₁)
  · exact (Nat.card_congr (Equiv.subtypeEquivRight fun φ => (hk φ).2.symm)).trans
      (g_group φ₂)

end TwoFields

/-! ## Not a product of fields: `X³` -/

section NoFields

variable (K : Type*) [Field K]

/-- The polynomial `X³` over `K`. -/
noncomputable abbrev cube : K[X] := X ^ 3

theorem cube_zero (i : Fin 3) : letter (cube K) 3 i ^ 3 = 0 := by
  have h := first_isRoot (isList_letter (f := cube K) (n := 3)) i
  rwa [eval₂_X_pow] at h

/-- `x₁` belongs to the basis, so it is not `0`. -/
theorem letter_ne_zero : letter (cube K) 3 0 ≠ 0 := by
  obtain ⟨b, hb⟩ := basis (n := 3) (by norm_num) (monic_X_pow (R := K) 3) (natDegree_X_pow 3)
  let k : Exponents 3 := fun i => ⟨if i = 0 then 1 else 0, by split_ifs with h <;> [subst h; skip] <;>
    simp⟩
  have h := b.ne_zero k
  rw [hb, Fin.prod_univ_three] at h
  simpa [k] using h

/-- The only maximal ideal is generated by `x₁, x₂, x₃`, and `A/M = K`. -/
theorem one_maximal (M : Ideal (RootRing (cube K) 3)) :
    (M.IsMaximal ↔ M = Ideal.span (Set.range (letter (cube K) 3))) ∧
      (M.IsMaximal → Function.Bijective fun c : K =>
        Ideal.Quotient.mk M (algebraMap K (RootRing (cube K) 3) c)) := by
  set J := Ideal.span (Set.range (letter (cube K) 3)) with hJ
  -- the letters lie in every maximal ideal
  have le {M : Ideal (RootRing (cube K) 3)} (hM : M.IsMaximal) : J ≤ M := by
    rw [hJ, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact hM.isPrime.mem_of_pow_mem 3 (by rw [cube_zero]; exact M.zero_mem)
  -- modulo the letters every element is a constant
  let q : K →+* RootRing (cube K) 3 ⧸ J := (Ideal.Quotient.mk J).comp (algebraMap K _)
  have onto : Function.Surjective q := by
    have h : (Ideal.Quotient.mkₐ K J).range = ⊥ := by
      rw [← Algebra.map_top, ← adjoin_letters, AlgHom.map_adjoin, eq_bot_iff, Algebra.adjoin_le_iff]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      have : Ideal.Quotient.mkₐ K J (letter (cube K) 3 i) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)
      rw [this]
      exact zero_mem _
    intro y
    have hy : y ∈ (Ideal.Quotient.mkₐ K J).range := Ideal.Quotient.mkₐ_surjective K J y
    rw [h] at hy
    exact Algebra.mem_bot.mp hy
  -- the numbering `0, 0, 0` gives a map to `K` that kills the letters
  have hlist : IsList (cube K) fun _ : Fin 3 => (0 : K) := by simp [IsList]
  let φ := (maps _ 3 K).symm ⟨_, hlist⟩
  have hφ : J ≤ RingHom.ker (φ : RootRing (cube K) 3 →+* K) := by
    rw [hJ, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact maps_symm_letter _ i
  have hne : J ≠ ⊤ := fun h => by
    have : (1 : RootRing (cube K) 3) ∈ RingHom.ker (φ : _ →+* K) :=
      hφ (h ▸ Submodule.mem_top)
    rw [RingHom.mem_ker, map_one] at this
    exact one_ne_zero this
  have hnt : Nontrivial (RootRing (cube K) 3 ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hne
  have hbij : Function.Bijective q := ⟨q.injective, onto⟩
  have hmax : J.IsMaximal := Ideal.Quotient.maximal_of_isField _
    ((RingEquiv.ofBijective _ hbij).symm.toMulEquiv.isField (Field.toIsField K))
  have hiff : M.IsMaximal ↔ M = J :=
    ⟨fun h => (hmax.eq_of_le h.ne_top (le h)).symm, fun h => h ▸ hmax⟩
  refine ⟨hiff, fun h => ?_⟩
  obtain rfl := hiff.mp h
  exact hbij

/-- `A` is not a product of fields: `x₁` is not `0` and its cube is `0`. -/
theorem not_product {ι : Type*} (F : ι → Type*) [∀ i, Field (F i)] :
    IsEmpty (RootRing (cube K) 3 ≃+* ((i : ι) → F i)) := by
  refine ⟨fun e => letter_ne_zero K (e.injective ?_)⟩
  rw [map_zero]
  funext i
  have h := congrFun (congrArg e (cube_zero K 0)) i
  rw [map_pow, map_zero] at h
  exact pow_eq_zero_iff (three_ne_zero) |>.mp h

end NoFields

/-- **fld.adjoin.eg-price-list**, with `A = RootRing f 3` the ring of all roots.
(1) For `f = X³ - 2` over `ℚ` the splitting field in `ℂ` is `ℚ(∛2, ω)`, with the real cube root and
`ω = e^(2πi/3)`; it has degree `6 = 3!`, `A` has one maximal ideal and is a field, and a polynomial with
rational coefficients vanishes at the three roots, in any extension and any numbering, exactly if it
lies in the ideal of the equations that say that they are the roots.
(2) `f = X³ - 3X + 1` has no rational root and is irreducible over `ℚ`; if `x` is a root, so is
`x² - 2`, and it differs from `x`; every splitting field `L` has degree `3`; `A` is a product of two
copies of `L`; the six numberings are the maps `A → L`; they form two groups of three, one for each
maximal ideal, and in one group `x₂ = x₁² - 2` holds, in the other `x₃ = x₁² - 2`.
(3) For `f = X³` over any field `K` we have `x₁³ = 0` and `x₁ ≠ 0`; the only maximal ideal is generated
by `x₁, x₂, x₃`, and `K → A/M` is bijective; `A` has dimension `6`, and it is not isomorphic to any
product of fields. -/
theorem priceList :
    ((Prices.c 3 : ℂ) = ((2 : ℝ) ^ (1 / (3 : ℕ) : ℝ) : ℝ) ∧
      adjoin ℚ ((X ^ 3 - C 2 : ℚ[X]).rootSet ℂ) = ℚ⟮Prices.c 3, Prices.ζ 3⟯ ∧
      finrank ℚ ℚ⟮Prices.c 3, Prices.ζ 3⟯ = 6 ∧
      Nat.card (MaximalSpectrum (RootRing (X ^ 3 - C 2 : ℚ[X]) 3)) = 1 ∧
      IsField (RootRing (X ^ 3 - C 2 : ℚ[X]) 3) ∧
      ∀ (S : Type*) [Field S] [Algebra ℚ S] (s : Fin 3 → S), IsList (X ^ 3 - C 2 : ℚ[X]) s →
        ∀ p, MvPolynomial.aeval s p = 0 ↔ p ∈ equations (X ^ 3 - C 2 : ℚ[X]) 3) ∧
    (g = X ^ 3 - 3 * X + 1 ∧ (∀ q : ℚ, eval q g ≠ 0) ∧ Irreducible g ∧
      (∀ (F : Type*) [Field F] [Algebra ℚ F] (x : F), aeval x g = 0 →
        aeval (x ^ 2 - 2) g = 0 ∧ x ^ 2 - 2 ≠ x) ∧
      ∀ (L : Type*) [Field L] [Algebra ℚ L] [IsSplittingField ℚ L g], finrank ℚ L = 3 ∧
        Nonempty (RootRing g 3 ≃ₐ[ℚ] (Fin 2 → L)) ∧ Nat.card (RootRing g 3 →ₐ[ℚ] L) = 6 ∧
        ∃ M₁ M₂ : MaximalSpectrum (RootRing g 3), M₁ ≠ M₂ ∧ (∀ M, M = M₁ ∨ M = M₂) ∧
          letter g 3 1 - (letter g 3 0 ^ 2 - 2) ∈ M₁.asIdeal ∧
          letter g 3 2 - (letter g 3 0 ^ 2 - 2) ∈ M₂.asIdeal ∧
          (∀ φ : RootRing g 3 →ₐ[ℚ] L,
            (RingHom.ker (φ : RootRing g 3 →+* L) = M₁.asIdeal ↔
              φ (letter g 3 1) = φ (letter g 3 0) ^ 2 - 2) ∧
            (RingHom.ker (φ : RootRing g 3 →+* L) = M₂.asIdeal ↔
              φ (letter g 3 2) = φ (letter g 3 0) ^ 2 - 2)) ∧
          Nat.card {φ : RootRing g 3 →ₐ[ℚ] L // φ (letter g 3 1) = φ (letter g 3 0) ^ 2 - 2} = 3 ∧
          Nat.card {φ : RootRing g 3 →ₐ[ℚ] L // φ (letter g 3 2) = φ (letter g 3 0) ^ 2 - 2} = 3) ∧
    ∀ (K : Type*) [Field K],
      letter (cube K) 3 0 ^ 3 = 0 ∧ letter (cube K) 3 0 ≠ 0 ∧
      (∀ M : Ideal (RootRing (cube K) 3),
        (M.IsMaximal ↔ M = Ideal.span (Set.range (letter (cube K) 3))) ∧
        (M.IsMaximal → Function.Bijective fun c : K =>
        Ideal.Quotient.mk M (algebraMap K (RootRing (cube K) 3) c))) ∧
      finrank K (RootRing (cube K) 3) = 6 ∧
      ∀ (ι : Type*) (F : ι → Type*) [∀ i, Field (F i)],
        IsEmpty (RootRing (cube K) 3 ≃+* ((i : ι) → F i)) :=
  ⟨⟨rfl, one_degree.1, one_degree.2.1, one_degree.2.2, one_isField,
      fun _ _ _ _ hs => one_equations hs⟩,
    ⟨rfl, g_no_root, g_irreducible, fun _ _ _ _ hx => ⟨g_next hx, g_not_fixed hx⟩,
      fun L _ _ _ => ⟨g_degree, two_groups L⟩⟩,
    fun K _ => ⟨cube_zero K 0, letter_ne_zero K, one_maximal K,
      (dimension (monic_X_pow 3) (natDegree_X_pow 3) (by norm_num)).2,
      fun _ F _ => not_product K F⟩⟩

end Arche.Lessons.Next.N3Adjoin.PriceList
