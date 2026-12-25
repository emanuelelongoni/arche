import Arche.Lessons.Galois.SquareRoots

set_option autoImplicit false

namespace Arche.Developments.AsManyAsDegree.Claim6

/-!
Certificate for the claim `m6` of `dev.fld.symmetry.torsor.as-many-as-the-degree`, stated in the
problem "Square roots of different primes".

The primes are `p i` with `i : Fin r`, and `r = 0` is allowed. `L` is a field of real numbers and
the square roots are the positive ones. The group `{1, -1}` is `ℤˣ`. That the extension is Galois,
its degree and its generator come from `Arche.Lessons.Galois.SquareRoots`. The signs are treated
as on the page.
-/

open IntermediateField Module
open scoped symmDiff
open Arche.Lessons.Galois

/-- A product of different primes, at least one, is not the square of a rational number. -/
theorem not_square {r : ℕ} {p : Fin r → ℕ} (hp : ∀ i, (p i).Prime) (inj : Function.Injective p)
    {I : Finset (Fin r)} (hI : I.Nonempty) : ¬ ∃ q : ℚ, q ^ 2 = ∏ i ∈ I, (p i : ℚ) := by
  rintro ⟨q, hq⟩
  obtain ⟨m, hm⟩ : IsSquare (∏ i ∈ I, p i) :=
    Rat.isSquare_natCast_iff.mp ⟨q, by rw [← pow_two, hq, Nat.cast_prod]⟩
  obtain ⟨i, hi⟩ := hI
  have h1 : p i ∣ m := by
    have h : p i ∣ m * m := hm ▸ Finset.dvd_prod_of_mem p hi
    exact ((hp i).dvd_mul.mp h).elim id id
  -- so `p i` divides the product of the others too
  have h2 : p i ∣ ∏ j ∈ I.erase i, p j := by
    apply Nat.dvd_of_mul_dvd_mul_left (hp i).pos
    rw [Finset.mul_prod_erase I p hi, hm]
    exact mul_dvd_mul h1 h1
  obtain ⟨j, hj, h⟩ := (hp i).prime.exists_mem_finset_dvd h2
  exact Finset.ne_of_mem_erase hj (inj ((Nat.prime_dvd_prime_iff_eq (hp i) (hp j)).mp h).symm)

section
variable {F : IntermediateField ℚ ℝ}

/-- A sign is known by what it does to a number that is not zero. -/
theorem sign_unique {w : F} (h0 : w ≠ 0) {ε δ : ℤˣ}
    (h : ((ε : ℤ) : F) * w = ((δ : ℤ) : F) * w) : ε = δ :=
  Units.ext (Int.cast_injective (mul_right_cancel₀ h0 h))

/-- If the square of `w` is rational, each automorphism changes `w` by a sign, and this gives
exactly one homomorphism to `{1, -1}`. -/
theorem exists_sign {w : F} (h0 : w ≠ 0) {q : ℚ} (hq : w ^ 2 = algebraMap ℚ F q) :
    ∃! χ : (F ≃ₐ[ℚ] F) →* ℤˣ, ∀ g, g w = ((χ g : ℤ) : F) * w := by
  have ex (g : F ≃ₐ[ℚ] F) : ∃ ε : ℤˣ, g w = ((ε : ℤ) : F) * w := by
    have h : g w ^ 2 = w ^ 2 := by rw [← map_pow, hq, AlgEquiv.commutes]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
    · exact ⟨1, by simp [h]⟩
    · exact ⟨-1, by simp [h]⟩
  choose ε hε using ex
  refine ⟨MonoidHom.mk' ε fun g h => sign_unique h0 ?_, hε, fun χ hχ => ?_⟩
  · rw [← hε, AlgEquiv.mul_apply, hε h, map_mul, map_intCast, hε g]
    push_cast
    ring
  · ext g : 1
    exact sign_unique h0 ((hχ g).symm.trans (hε g))

end

/-- The claim `m6`. -/
theorem certificate {r : ℕ} (p : Fin r → ℕ) (hp : ∀ i, (p i).Prime) (inj : Function.Injective p)
    (L : IntermediateField ℚ ℝ) (hL : L = adjoin ℚ (Set.range fun i => √(p i : ℝ))) :
    IsGalois ℚ L ∧
    -- `w I` is the number `√d_I` as an element of `L`
    ∃ w : Finset (Fin r) → L, (∀ I, (w I : ℝ) = √(∏ i ∈ I, (p i : ℝ))) ∧
      (∀ I : Finset (Fin r), I.Nonempty →
        (¬ ∃ q : ℚ, q ^ 2 = ∏ i ∈ I, (p i : ℚ)) ∧ ∃ g : L ≃ₐ[ℚ] L, g (w I) = -w I) ∧
      -- the homomorphisms `χ_I` exist, and different sets give different ones
      (∃ χ : Finset (Fin r) → (L ≃ₐ[ℚ] L) →* ℤˣ,
        (∀ I g, g (w I) = ((χ I g : ℤ) : L) * w I) ∧
        (∀ I (ψ : (L ≃ₐ[ℚ] L) →* ℤˣ), (∀ g, g (w I) = ((ψ g : ℤ) : L) * w I) → ψ = χ I) ∧
        (∀ I, χ I = ∏ i ∈ I, χ {i}) ∧ Function.Injective χ) ∧
      Nat.card (L ≃ₐ[ℚ] L) = 2 ^ r ∧ finrank ℚ L = 2 ^ r ∧
      -- the signs can be changed independently
      (∀ ε : Fin r → ℤˣ, ∃! g : L ≃ₐ[ℚ] L, ∀ i, g (w {i}) = ((ε i : ℤ) : L) * w {i}) ∧
      ℚ⟮∑ i, √(p i : ℝ)⟯ = L := by
  -- the lemmas of `SquareRoots` speak of a finite set of numbers
  let s : Finset ℕ := Finset.univ.map ⟨p, inj⟩
  have hs : ∀ n ∈ s, n.Prime := by
    intro n hn
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hn
    exact hp i
  have hLs : L = SquareRoots.L s := by
    have h : SquareRoots.root '' (s : Set ℕ) = Set.range fun i => √(p i : ℝ) := by
      ext x
      simp [s, SquareRoots.root]
    rw [hL, SquareRoots.L, h]
  have hcard : s.card = r := by simp [s]
  have split := SquareRoots.splitting s
  have deg := (SquareRoots.degree s hs).1
  have gen := congrArg IntermediateField.lift (SquareRoots.generates s)
  rw [lift_adjoin_simple, lift_top] at gen
  rw [hcard] at deg
  have hsum : ((∑ i : s, SquareRoots.r s i : SquareRoots.L s) : ℝ) = ∑ i, √(p i : ℝ) := by
    rw [IntermediateField.coe_sum]
    change ∑ i : s, √((i : ℕ) : ℝ) = _
    rw [Finset.sum_coe_sort s fun n : ℕ => √(n : ℝ), Finset.sum_map]
    rfl
  rw [hsum] at gen
  rw [← hLs] at split deg gen
  have fin : FiniteDimensional ℚ L :=
    Polynomial.IsSplittingField.finiteDimensional L (∏ i ∈ s, SquareRoots.P i)
  have nor : Normal ℚ L := Normal.of_isSplittingField (∏ i ∈ s, SquareRoots.P i)
  have gal : IsGalois ℚ L := ⟨⟩
  have card : Nat.card (L ≃ₐ[ℚ] L) = 2 ^ r := (IsGalois.card_aut_eq_finrank ℚ L).trans deg
  -- the numbers `√d_I` lie in `L`
  have hprod (I : Finset (Fin r)) : √(∏ i ∈ I, (p i : ℝ)) = ∏ i ∈ I, √(p i : ℝ) :=
    Real.sqrt_prod I fun i _ => Nat.cast_nonneg _
  have mem (I : Finset (Fin r)) : √(∏ i ∈ I, (p i : ℝ)) ∈ L := by
    rw [hprod, hL]
    exact prod_mem fun i _ => subset_adjoin _ _ ⟨i, rfl⟩
  let w (I : Finset (Fin r)) : L := ⟨_, mem I⟩
  have w0 (I) : w I ≠ 0 := by
    intro h
    have h1 : √(∏ i ∈ I, (p i : ℝ)) = 0 := congrArg Subtype.val h
    rw [hprod] at h1
    obtain ⟨i, -, h2⟩ := Finset.prod_eq_zero_iff.mp h1
    exact (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hp i).pos)).ne' h2
  have wsq (I) : w I ^ 2 = algebraMap ℚ L (∏ i ∈ I, (p i : ℚ)) := by
    apply Subtype.ext
    change √(∏ i ∈ I, (p i : ℝ)) ^ 2 = ((∏ i ∈ I, (p i : ℚ) : ℚ) : ℝ)
    rw [Real.sq_sqrt (Finset.prod_nonneg fun i _ => Nat.cast_nonneg _)]
    push_cast
    rfl
  have wprod (I) : w I = ∏ i ∈ I, w {i} := by
    apply L.val.injective
    rw [map_prod]
    change √(∏ i ∈ I, (p i : ℝ)) = ∏ i ∈ I, √(∏ j ∈ {i}, (p j : ℝ))
    simp_rw [Finset.prod_singleton]
    exact hprod I
  -- (a): `√d_I` is not rational, so some `g` moves it, and then it changes the sign
  have moved (I : Finset (Fin r)) (hI : I.Nonempty) : ∃ g : L ≃ₐ[ℚ] L, g (w I) = -w I := by
    by_contra! no
    have fixed (g : L ≃ₐ[ℚ] L) : g (w I) = w I := by
      have h : g (w I) ^ 2 = w I ^ 2 := by rw [← map_pow, wsq, AlgEquiv.commutes]
      exact (sq_eq_sq_iff_eq_or_eq_neg.mp h).resolve_right (no g)
    obtain ⟨q, hq⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (w I)).mpr fixed
    refine not_square hp inj hI ⟨q, (algebraMap ℚ L).injective ?_⟩
    rw [map_pow, hq, wsq]
  -- (b): the homomorphisms
  choose χ hχ uni using fun I => exists_sign (w0 I) (wsq I)
  have χprod (I) : χ I = ∏ i ∈ I, χ {i} := by
    refine (uni I _ fun g => ?_).symm
    rw [wprod I, map_prod, Finset.prod_congr rfl fun i _ => hχ {i} g, Finset.prod_mul_distrib,
      MonoidHom.finsetProd_apply]
    push_cast
    rfl
  have χinj : Function.Injective χ := by
    intro I J h
    -- in the product the indices that lie in both sets cancel
    have two (I) (g) : χ I g * χ I g = 1 := Int.units_mul_self _
    have hM : χ (I ∆ J) = 1 := by
      ext g : 1
      have e1 : χ (I ∆ J) g * (χ (I ∩ J) g * χ (I ∩ J) g) = χ I g * χ J g := by
        simp only [χprod (I ∆ J), χprod (I ∩ J), χprod I, χprod J, MonoidHom.finsetProd_apply]
        rw [← Finset.prod_union_inter (s₁ := I) (s₂ := J), ← mul_assoc,
          ← Finset.prod_union (Finset.disjoint_left.mpr fun i h1 h2 => by
            simp only [Finset.mem_symmDiff, Finset.mem_inter] at h1 h2; tauto)]
        congr 2
        ext i
        simp only [Finset.mem_union, Finset.mem_symmDiff, Finset.mem_inter]
        tauto
      rwa [two, mul_one, h, two] at e1
    by_contra ne
    obtain ⟨g, hg⟩ := moved (I ∆ J) (Finset.ne_empty_iff_nonempty.mp fun e =>
      ne (symmDiff_eq_bot.mp e))
    have h1 := hχ (I ∆ J) g
    rw [hM, hg] at h1
    have h2 : -w (I ∆ J) = w (I ∆ J) := by simpa using h1
    exact w0 _ (self_eq_neg.mp h2.symm)
  -- the signs at the `√p_i` determine `g`, and there are as many `g` as choices of signs
  have code : Function.Bijective fun (g : L ≃ₐ[ℚ] L) (i : Fin r) => χ {i} g := by
    have : Finite (L ≃ₐ[ℚ] L) := Nat.finite_of_card_ne_zero (by rw [card]; positivity)
    refine (Nat.bijective_iff_injective_and_card _).mpr ⟨fun g h e => ?_, ?_⟩
    · have eq : g.toAlgHom = h.toAlgHom := by
        subst hL
        apply adjoin_algHom_ext ℚ
        rintro _ ⟨i, rfl⟩
        have e1 : g (w {i}) = h (w {i}) := by
          rw [hχ, hχ, show χ {i} g = χ {i} h from congrFun e i]
        have e2 : w {i} = ⟨√(p i : ℝ), subset_adjoin _ _ ⟨i, rfl⟩⟩ :=
          Subtype.ext (by simp [w])
        rwa [e2] at e1
      exact AlgEquiv.ext fun x => DFunLike.congr_fun eq x
    · rw [card]
      simp
  refine ⟨gal, w, fun _ => rfl, fun I hI => ⟨not_square hp inj hI, moved I hI⟩,
    ⟨χ, hχ, uni, χprod, χinj⟩, card, deg, fun ε => ?_, gen⟩
  obtain ⟨g, hg⟩ := code.2 ε
  refine ⟨g, fun i => by rw [hχ, ← hg], fun h hh => code.1 (hg.symm ▸ funext fun i => ?_)⟩
  exact sign_unique (w0 {i}) ((hχ {i} h).symm.trans (hh i))

end Arche.Developments.AsManyAsDegree.Claim6
