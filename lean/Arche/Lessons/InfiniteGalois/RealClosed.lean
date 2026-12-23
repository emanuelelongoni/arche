import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.FieldTheory.KummerExtension
import Mathlib.FieldTheory.Perfect
import Mathlib.GroupTheory.Sylow
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic
import Arche.Lessons.InfiniteGalois.ArtinSchreier

/-!
The theorem of Artin and Schreier: a proper subfield of finite degree in an algebraically closed
field is real closed.
-/

namespace Arche.Lessons.InfiniteGalois.RealClosed

open IntermediateField Polynomial Module

section step1
variable {R C : Type*} [Field R] [Field C] [Algebra R C]

/-- Step 1. If `a` is not a `p`-th power, then a root of `x ^ (p ^ m) - a` has degree at least
`p ^ m`. The minimal polynomial is `(x - β) ^ d`, and one coefficient of it shows that
`β ^ (p ^ j)` is in `R`, where `p ^ j` is the exact power of `p` in `d`. -/
theorem degree_root (p : ℕ) [hp : Fact p.Prime] [CharP R p] (a : R) (no : ∀ b : R, b ^ p ≠ a)
    (β : C) (m : ℕ) (hβ : β ^ p ^ m = algebraMap R C a) : p ^ m ≤ (minpoly R β).natDegree := by
  have : CharP C p := charP_of_injective_algebraMap (algebraMap R C).injective p
  have int : IsIntegral R β := ⟨X ^ p ^ m - Polynomial.C a,
    monic_X_pow_sub_C a (pow_ne_zero m hp.out.ne_zero), by simp [hβ]⟩
  let g := minpoly R β
  have mon : (g.map (algebraMap R C)).Monic := (minpoly.monic int).map _
  have dvd : g.map (algebraMap R C) ∣ (X - Polynomial.C β) ^ p ^ m := by
    have h := Polynomial.map_dvd (algebraMap R C)
      (minpoly.dvd R β (p := X ^ p ^ m - Polynomial.C a) (by simp [hβ]))
    rwa [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, ← hβ, map_pow,
      ← sub_pow_char_pow] at h
  obtain ⟨d, -, ass⟩ := (dvd_prime_pow (prime_X_sub_C β) _).mp dvd
  have eq : g.map (algebraMap R C) = (X - Polynomial.C β) ^ d :=
    eq_of_monic_of_associated mon ((monic_X_sub_C β).pow d) ass
  have deg : g.natDegree = d := by
    rw [← natDegree_map (algebraMap R C), eq, natDegree_pow, natDegree_X_sub_C, mul_one]
  have d0 : d ≠ 0 := by rw [← deg]; exact (minpoly.natDegree_pos int).ne'
  obtain ⟨j, d', nd, hd⟩ := Nat.exists_eq_pow_mul_and_not_dvd d0 p hp.out.ne_one
  have d'0 : d' ≠ 0 := by rintro rfl; exact nd (dvd_zero p)
  let γ := β ^ p ^ j
  -- the coefficient of `x ^ (d - p ^ j)` is `- d' γ`
  have coef : algebraMap R C (g.coeff ((d' - 1) * p ^ j)) = -((d' : C) * γ) := by
    have form : (X - Polynomial.C β) ^ d = expand C (p ^ j) ((X + Polynomial.C (-γ)) ^ d') := by
      rw [hd, pow_mul, sub_pow_char_pow, map_pow, map_add, expand_X, expand_C, map_neg,
        ← sub_eq_add_neg, map_pow]
    rw [← coeff_map, eq, form, coeff_expand_mul (pow_pos hp.out.pos j), coeff_X_add_C_pow,
      Nat.sub_sub_self (Nat.one_le_iff_ne_zero.mpr d'0), pow_one,
      ← Nat.choose_symm (Nat.sub_le d' 1), Nat.sub_sub_self (Nat.one_le_iff_ne_zero.mpr d'0),
      Nat.choose_one_right]
    ring
  have d'R : (d' : R) ≠ 0 := fun h => nd ((CharP.cast_eq_zero_iff R p d').mp h)
  obtain ⟨c, hc⟩ : ∃ c : R, algebraMap R C c = γ := by
    refine ⟨-(g.coeff ((d' - 1) * p ^ j)) / d', ?_⟩
    rw [map_div₀, map_neg, coef, map_natCast, neg_neg, mul_div_cancel_left₀]
    rw [← map_natCast (algebraMap R C)]
    exact (_root_.map_ne_zero _).mpr d'R
  have mj : m ≤ j := by
    by_contra! lt
    refine no (c ^ p ^ (m - j - 1)) ((algebraMap R C).injective ?_)
    rw [← pow_mul, ← pow_succ, map_pow, hc, ← hβ, ← pow_mul, ← pow_add]
    congr 2; omega
  change p ^ m ≤ g.natDegree
  rw [deg, hd]
  exact (Nat.pow_le_pow_right hp.out.pos mj).trans (Nat.le_mul_of_pos_right _ (by omega))

/-- Step 1. The extension `C/R` is Galois. -/
theorem galois [IsAlgClosed C] [FiniteDimensional R C] : IsGalois R C := by
  have perfect : PerfectField R := by
    obtain ⟨p, hchar⟩ := CharP.exists R
    rcases CharP.char_is_prime_or_zero R p with hp | rfl
    · have : Fact p.Prime := ⟨hp⟩
      have : ExpChar R p := ExpChar.prime hp
      have : PerfectRing R p := PerfectRing.ofSurjective R p fun a => by
        by_contra! no
        let m := finrank R C
        obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap R C a) (pow_pos hp.pos m)
        have low := degree_root p a no β m hβ
        have up := minpoly.natDegree_le (A := R) β
        exact absurd (low.trans up) (not_le.mpr (Nat.lt_pow_self hp.one_lt))
      exact PerfectRing.toPerfectField R p
    · have : CharZero R := CharP.charP_to_charZero R
      infer_instance
  have : Normal R C := normal_iff.mpr fun x =>
    ⟨Algebra.IsIntegral.isIntegral x, IsAlgClosed.splits _⟩
  exact {}

end step1

section prime
variable {K C : Type*} [Field K] [Field C] [Algebra K C]

theorem mem_bot_of_range {α : C} (h : α ∈ Set.range (algebraMap K C)) (top : K⟮α⟯ = ⊤) :
    finrank K C = 1 := by
  have : K⟮α⟯ = ⊥ := adjoin_simple_eq_bot_iff.mpr (mem_bot.mpr h)
  rw [← finrank_top', ← top, this, IntermediateField.finrank_bot]

/-- The generation of a cyclic extension of degree `p` in characteristic `p`, from the additive
form of Hilbert's theorem 90 for the element `1` of trace `0`. -/
theorem generator [FiniteDimensional K C] [IsGalois K C] {p : ℕ} [hp : Fact p.Prime] [CharP K p]
    (deg : finrank K C = p) :
    ∃ (α : C) (c : K), α ^ p - α = algebraMap K C c ∧ K⟮α⟯ = ⊤ := by
  have : CharP C p := charP_of_injective_algebraMap (algebraMap K C).injective p
  have card : Nat.card Gal(C/K) = p := (IsGalois.card_aut_eq_finrank K C).trans deg
  obtain ⟨s, gen⟩ := (isCyclic_of_prime_card card).exists_generator
  obtain ⟨b, hb⟩ := HilbertNinety.cyclic s gen (1 : C) (by
    simp only [map_one, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, card,
      nsmul_eq_mul, mul_one, CharP.cast_eq_zero])
  have move : s (-b) = -b + 1 := by rw [map_neg]; linear_combination -hb
  have fixed : ∀ t : Gal(C/K), t ((-b) ^ p - -b) = (-b) ^ p - -b := by
    intro t
    obtain ⟨i, rfl : s ^ i = t⟩ := mem_powers_iff_mem_zpowers.mpr (gen t)
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ, AlgEquiv.mul_apply, map_sub, map_pow, move, add_pow_char, one_pow,
        add_sub_add_right_eq_sub, ih]
  obtain ⟨c, hc⟩ := (IsGalois.mem_range_algebraMap_iff_fixed _).mpr fixed
  refine ⟨-b, c, hc.symm, ?_⟩
  rcases (isSimpleOrder_of_finrank_prime K C (deg.symm ▸ hp.out)).eq_bot_or_eq_top K⟮-b⟯ with h | h
  · obtain ⟨k, hk⟩ := mem_bot.mp (h ▸ mem_adjoin_simple_self K (-b))
    rw [← hk, s.commutes] at move
    simp at move
  · exact h

/-- Step 2. The degree is not the characteristic. -/
theorem not_characteristic [IsAlgClosed C] [FiniteDimensional K C] [IsGalois K C] {p : ℕ}
    [hp : Fact p.Prime] [CharP K p] (deg : finrank K C = p) : False := by
  have : CharP C p := charP_of_injective_algebraMap (algebraMap K C).injective p
  obtain ⟨α, c, hα, top⟩ := generator deg
  -- `x ^ p - x - c` has no root in `K`
  have noroot (x : K) : x ^ p - x ≠ c := by
    intro hx
    obtain ⟨k, hk⟩ := ArtinSchreier.other_root (K := K) (p := p) (x := α) (α := algebraMap K C x)
      (by rw [hα, ← hx, map_sub, map_pow])
    have := mem_bot_of_range (K := K) (α := α)
      ⟨x + ArtinSchreier.prime p K k, by rw [map_add, ← hk]⟩ top
    exact hp.out.ne_one (deg.symm.trans this)
  have int : IsIntegral K α := Algebra.IsIntegral.isIntegral α
  have degα : (minpoly K α).natDegree = p := by
    rw [← adjoin.finrank int, top, finrank_top', deg]
  obtain ⟨β, hβ⟩ := ArtinSchreier.exists_root (p := p) (K := C) (Ω := C)
    (algebraMap K C c * α ^ (p - 1))
  rw [Algebra.algebraMap_self_apply] at hβ
  -- `β = ∑ b_j α ^ j` with `j < p`
  obtain ⟨g, low, hg⟩ : ∃ g : K[X], g.natDegree < p ∧ aeval α g = β := by
    let pb := adjoin.powerBasis int
    obtain ⟨g, hg, h⟩ := pb.exists_eq_aeval (⟨β, top ▸ mem_top⟩ : K⟮α⟯)
    refine ⟨g, by rwa [adjoin.powerBasis_dim, degα] at hg, ?_⟩
    have := congrArg Subtype.val h
    rw [adjoin.powerBasis_gen] at this
    rw [show β = _ from this]
    simp
  -- `β ^ p = ∑ b_j ^ p (α + c) ^ j`
  let f := g.map (frobenius K p)
  have power : aeval α (taylor c f) = β ^ p := by
    have shift : α + algebraMap K C c = α ^ p := by rw [← hα]; ring
    rw [taylor_apply, aeval_comp, map_add, aeval_X, aeval_C, shift, ← hg, ← map_pow,
      ← map_frobenius_expand p g, map_expand, expand_aeval]
  have lowf : f.natDegree < p := (natDegree_map_le).trans_lt low
  let H := taylor c f - g - Polynomial.C c * X ^ (p - 1)
  have lowH : H.natDegree < p := by
    have pos := hp.out.pos
    refine (natDegree_sub_le _ _).trans_lt (max_lt ((natDegree_sub_le _ _).trans_lt
      (max_lt (by rwa [natDegree_taylor]) low)) ((natDegree_C_mul_X_pow_le _ _).trans_lt (by omega)))
  have zero : H = 0 := by
    by_contra ne
    have := natDegree_le_of_dvd (minpoly.dvd K α (p := H) (by
      simp only [H, map_sub, map_mul, map_pow, aeval_X, aeval_C, power, hg]
      rw [hβ, sub_self])) ne
    omega
  -- compare the coefficients of `α ^ (p-1)`
  have lead : (taylor c f).coeff (p - 1) = f.coeff (p - 1) := by
    rcases (show f.natDegree ≤ p - 1 by omega).lt_or_eq with h | h
    · rw [coeff_eq_zero_of_natDegree_lt h, coeff_eq_zero_of_natDegree_lt (by
        rwa [natDegree_taylor])]
    · rw [← h, coeff_taylor_natDegree, leadingCoeff]
  have := congrArg (fun q => q.coeff (p - 1)) zero
  simp only [H, coeff_sub, lead, f, coeff_map, frobenius_def, coeff_C_mul, coeff_X_pow, ite_true,
    mul_one, coeff_zero] at this
  exact noroot (g.coeff (p - 1)) (sub_eq_zero.mp this)

/-- Step 3. A Galois extension `C/K` of prime degree has degree two, and `-1` is not a square. -/
theorem prime_degree [IsAlgClosed C] [FiniteDimensional K C] [IsGalois K C] {l : ℕ}
    (hl : l.Prime) (deg : finrank K C = l) : l = 2 ∧ ¬ IsSquare (-1 : K) := by
  have : Fact l.Prime := ⟨hl⟩
  have : NeZero l := ⟨hl.ne_zero⟩
  have l0 : (l : K) ≠ 0 := fun h => by
    have := (CharP.charP_iff_prime_eq_zero (R := K) hl).mpr h
    exact not_characteristic (K := K) (C := C) deg
  -- the roots of unity of order `l` are in `K`
  obtain ⟨z, hz⟩ : ∃ z : K, IsPrimitiveRoot z l := by
    have : NeZero (l : C) := ⟨by
      rw [← map_natCast (algebraMap K C)]; exact (_root_.map_ne_zero _).mpr l0⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot C l
    have int : IsIntegral K ζ := Algebra.IsIntegral.isIntegral ζ
    have small : (minpoly K ζ).natDegree ≤ l - 1 := by
      have root : aeval ζ (cyclotomic l K) = 0 := by
        rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
        exact hζ.isRoot_cyclotomic hl.pos
      have := natDegree_le_of_dvd (minpoly.dvd K ζ root) (cyclotomic_ne_zero l K)
      rwa [natDegree_cyclotomic, Nat.totient_prime hl] at this
    have one : (minpoly K ζ).natDegree = 1 := by
      refine ((Nat.dvd_prime hl).mp (deg ▸ minpoly.degree_dvd int)).resolve_right fun h => ?_
      have := hl.pos
      omega
    obtain ⟨z, rfl⟩ := minpoly.natDegree_eq_one_iff.mp one
    exact ⟨z, hζ.of_map_of_injective (algebraMap K C).injective⟩
  have roots := hz.card_rootsOfUnity
  have : IsCyclic Gal(C/K) :=
    isCyclic_of_prime_card ((IsGalois.card_aut_eq_finrank K C).trans deg)
  obtain ⟨α, ⟨a, ha⟩, top⟩ := exists_root_adjoin_eq_top_of_isCyclic K C
    ⟨z, (mem_primitiveRoots finrank_pos).mpr (deg.symm ▸ hz)⟩
  rw [deg] at ha
  have nopower (b : K) : b ^ l ≠ a := by
    intro hb
    have inK : α ∈ Set.range (algebraMap K C) := by
      by_cases b0 : b = 0
      · refine ⟨0, ?_⟩
        rw [← hb, b0, zero_pow hl.ne_zero, map_zero] at ha
        rw [map_zero, pow_eq_zero_iff hl.ne_zero |>.mp ha.symm]
      · obtain ⟨ζ, hζ⟩ := Kummer.other_root (K := K) hl.one_le roots
          ((_root_.map_ne_zero (algebraMap K C)).mpr b0) (x := α) (by rw [← ha, ← hb, map_pow])
        exact ⟨_, (map_mul _ _ _).trans hζ.symm⟩
    exact hl.ne_one (deg.symm.trans (mem_bot_of_range inK top))
  -- the norm of `α`
  have int : IsIntegral K α := Algebra.IsIntegral.isIntegral α
  have degα : (minpoly K α).natDegree = l := by
    rw [← adjoin.finrank int, top, finrank_top', deg]
  have minp : minpoly K α = X ^ l - Polynomial.C a := by
    refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic int) (monic_X_pow_sub_C a hl.ne_zero)
      (minpoly.dvd K α (by simp [ha])) ?_).symm
    rw [natDegree_X_pow_sub_C, degα]
  have norm : Algebra.norm K α = (-1) ^ l * -a := by
    have h := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly (adjoin.powerBasis int)
    rw [adjoin.powerBasis_gen, adjoin.powerBasis_dim, degα, minpoly_gen, minp] at h
    have one : finrank K⟮α⟯ C = 1 := by rw [top]; exact IntermediateField.finrank_top
    rw [Algebra.norm_eq_norm_adjoin, one, pow_one, h]
    simp [hl.ne_zero.symm]
  -- the norm of an `l`-th root of `α`
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq α hl.pos
  have hb : Algebra.norm K β ^ l = (-1) ^ l * -a := by rw [← map_pow, hβ, norm]
  have two : l = 2 := by
    refine (Nat.Prime.eq_two_or_odd' hl).resolve_right fun odd => ?_
    refine nopower (Algebra.norm K β) ?_
    rw [hb, odd.neg_one_pow]; ring
  refine ⟨two, ?_⟩
  rintro ⟨d, hd⟩
  subst two
  exact nopower (d * Algebra.norm K β) (by rw [mul_pow, hb]; linear_combination a * hd)

/-- Step 4, the case of degree four. There is a field `K'` that contains `i` and over which `C` has
degree two, against the third step. -/
theorem not_four [IsAlgClosed C] [FiniteDimensional K C] [IsGalois K C] (deg : finrank K C = 4) :
    False := by
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : C) (by norm_num : 0 < 2)
  obtain ⟨K', hiK, hK⟩ : ∃ K' : IntermediateField K C, i ∈ K' ∧ finrank K' C = 2 := by
    have int : IsIntegral K i := Algebra.IsIntegral.isIntegral i
    by_cases h : i ∈ Set.range (algebraMap K C)
    · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      obtain ⟨H, hH⟩ := Sylow.exists_subgroup_card_pow_prime (G := Gal(C/K)) 2 (n := 1) (by
        rw [IsGalois.card_aut_eq_finrank, deg]; norm_num)
      obtain ⟨k, rfl⟩ := h
      exact ⟨fixedField H, IntermediateField.algebraMap_mem _ k, by
        rw [finrank_fixedField_eq_card, hH, pow_one]⟩
    · refine ⟨K⟮i⟯, mem_adjoin_simple_self K i, ?_⟩
      have up : (minpoly K i).natDegree ≤ 2 := by
        have := natDegree_le_of_dvd (minpoly.dvd K i (p := X ^ 2 - Polynomial.C (-1)) (by
          simp [hi])) (monic_X_pow_sub_C (-1 : K) two_ne_zero).ne_zero
        rwa [natDegree_X_pow_sub_C] at this
      have ne : (minpoly K i).natDegree ≠ 1 := fun e => h (minpoly.natDegree_eq_one_iff.mp e)
      have pos := minpoly.natDegree_pos int
      have two : finrank K K⟮i⟯ = 2 := by rw [adjoin.finrank int]; omega
      have := finrank_mul_finrank K K⟮i⟯ C
      rw [two, deg] at this
      omega
  refine (prime_degree (K := K') (C := C) Nat.prime_two hK).2 ⟨⟨i, hiK⟩, Subtype.val_injective ?_⟩
  change (-1 : C) = i * i
  rw [← hi, sq]

/-- Step 4. The degree is two, `-1` is not a square in `R`, and `C = R(i)`. -/
theorem degree_two (R C : Type*) [Field R] [Field C] [Algebra R C] [IsAlgClosed C]
    [FiniteDimensional R C] (proper : ¬ Function.Surjective (algebraMap R C)) :
    finrank R C = 2 ∧ ¬ IsSquare (-1 : R) ∧ ∀ i : C, i ^ 2 = -1 → R⟮i⟯ = ⊤ := by
  have gal : IsGalois R C := galois
  have card := IsGalois.card_aut_eq_finrank R C
  have ne : finrank R C ≠ 1 := fun h => proper fun x => by
    have := mem_bot.mp ((bot_eq_top_iff_finrank_eq_one.mpr h) ▸ mem_top : x ∈ (⊥ : IntermediateField R C))
    exact this
  -- only the prime two divides the order of the group
  have primes {l : ℕ} (hl : l.Prime) (d : l ∣ Nat.card Gal(C/R)) : l = 2 := by
    have : Fact l.Prime := ⟨hl⟩
    obtain ⟨s, hs⟩ := exists_prime_orderOf_dvd_card' l d
    refine (prime_degree (K := fixedField (Subgroup.zpowers s)) (C := C) hl ?_).1
    rw [finrank_fixedField_eq_card, Nat.card_zpowers, hs]
  have pow := Nat.eq_prime_pow_of_unique_prime_dvd (Nat.card_pos (α := Gal(C/R))).ne' primes
  set k := (Nat.card Gal(C/R)).primeFactorsList.length
  have k0 : k ≠ 0 := fun h => ne (by rw [← card, pow, h, pow_zero])
  have k2 : ¬ 2 ≤ k := by
    intro h
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨H, hH⟩ := Sylow.exists_subgroup_card_pow_prime (G := Gal(C/R)) 2 (n := 2) (by
      rw [pow]; exact pow_dvd_pow 2 h)
    exact not_four (K := fixedField H) (C := C) (by rw [finrank_fixedField_eq_card, hH]; norm_num)
  have deg : finrank R C = 2 := by
    rw [← card, pow, show k = 1 by omega, pow_one]
  have nosq := (prime_degree (K := R) (C := C) Nat.prime_two deg).2
  refine ⟨deg, nosq, fun i hi => ?_⟩
  refine ((isSimpleOrder_of_finrank_prime R C
    (deg.symm ▸ Nat.prime_two)).eq_bot_or_eq_top R⟮i⟯).resolve_left fun h => ?_
  obtain ⟨r, rfl⟩ := mem_bot.mp (h ▸ mem_adjoin_simple_self R i)
  exact nosq ⟨r, (algebraMap R C).injective (by rw [map_neg, map_one, ← hi, map_mul, sq])⟩

end prime

section step5
variable {R C : Type*} [Field R] [Field C] [Algebra R C]

/-- Coordinates in `C = R(i)`. -/
theorem coordinates [FiniteDimensional R C] (deg : finrank R C = 2) (nosq : ¬ IsSquare (-1 : R))
    {i : C} (hi : i ^ 2 = -1) :
    (∀ z : C, ∃ u v : R, z = algebraMap R C u + i * algebraMap R C v) ∧
    ∀ x y : R, algebraMap R C x + i * algebraMap R C y = 0 → x = 0 ∧ y = 0 := by
  have indep (x y : R) (h : algebraMap R C x + i * algebraMap R C y = 0) : x = 0 ∧ y = 0 := by
    have y0 : y = 0 := by
      by_contra ne
      refine nosq ⟨x / y, (algebraMap R C).injective ?_⟩
      have ne' : algebraMap R C y ≠ 0 := (_root_.map_ne_zero _).mpr ne
      rw [map_neg, map_one, map_mul, map_div₀, ← hi]
      field_simp
      linear_combination (i * algebraMap R C y - algebraMap R C x) * h
    rw [y0, map_zero, mul_zero, add_zero] at h
    exact ⟨(map_eq_zero _).mp h, y0⟩
  refine ⟨fun z => ?_, indep⟩
  have li : LinearIndependent R ![(1 : C), i] := LinearIndependent.pair_iff.mpr fun s t h =>
    indep s t (by rw [← h, Algebra.smul_def, Algebra.smul_def, mul_one, mul_comm i])
  have top := li.span_eq_top_of_card_eq_finrank' (by simp [deg])
  have mem : z ∈ Submodule.span R (Set.range ![(1 : C), i]) := top ▸ Submodule.mem_top
  rw [Matrix.range_cons_cons_empty, Submodule.mem_span_pair] at mem
  obtain ⟨u, v, h⟩ := mem
  exact ⟨u, v, by rw [← h, Algebra.smul_def, Algebra.smul_def, mul_one, mul_comm i]⟩

/-- fld.infinite-galois.real-closed.proof. The field `R` has characteristic `0`, `-1` is not a
square, `C = R(i)` has degree two over `R`; exactly one of `a` and `-a` is a square for `a ≠ 0`;
"`y - x` is a square" is an order of the field, and it is the only one. -/
theorem realClosed (R C : Type*) [Field R] [Field C] [Algebra R C] [IsAlgClosed C]
    [FiniteDimensional R C] (proper : ¬ Function.Surjective (algebraMap R C)) :
    (CharZero R ∧ ¬ IsSquare (-1 : R) ∧ (∃ i : C, i ^ 2 = -1 ∧ R⟮i⟯ = ⊤) ∧ finrank R C = 2) ∧
    (∀ a : R, a ≠ 0 → (IsSquare a ∨ IsSquare (-a)) ∧ ¬ (IsSquare a ∧ IsSquare (-a))) ∧
    (∃ _ : LinearOrder R, IsStrictOrderedRing R ∧ ∀ x y : R, x ≤ y ↔ IsSquare (y - x)) ∧
    ∀ _ : LinearOrder R, IsStrictOrderedRing R → ∀ x y : R, x ≤ y ↔ IsSquare (y - x) := by
  obtain ⟨deg, nosq, gen⟩ := degree_two R C proper
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : C) (by norm_num : 0 < 2)
  obtain ⟨coord, indep⟩ := coordinates deg nosq hi
  -- every element `x + i y` is a square `(u + i v) ^ 2`; compare coordinates
  have root (x y : R) : ∃ u v : R, x = u ^ 2 - v ^ 2 ∧ y = 2 * (u * v) := by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap R C x + i * algebraMap R C y)
      (by norm_num : 0 < 2)
    obtain ⟨u, v, rfl⟩ := coord z
    have h := indep (x - (u ^ 2 - v ^ 2)) (y - 2 * (u * v)) (by
      simp only [map_sub, map_pow, map_mul, map_ofNat]
      linear_combination -hz + algebraMap R C v ^ 2 * hi)
    exact ⟨u, v, sub_eq_zero.mp h.1, sub_eq_zero.mp h.2⟩
  -- a sum of two squares is a square
  have add {x y : R} (hx : IsSquare x) (hy : IsSquare y) : IsSquare (x + y) := by
    obtain ⟨x, rfl⟩ := hx
    obtain ⟨y, rfl⟩ := hy
    obtain ⟨u, v, hx, hy⟩ := root x y
    exact ⟨u ^ 2 + v ^ 2, by rw [hx, hy]; ring⟩
  have char : CharZero R := by
    obtain ⟨p, hchar⟩ := CharP.exists R
    rcases Nat.eq_zero_or_pos p with rfl | pos
    · exact CharP.charP_to_charZero R
    · have ones (m : ℕ) : IsSquare (m : R) := by
        induction m with
        | zero => exact ⟨0, by simp⟩
        | succ m ih => rw [Nat.cast_succ]; exact add ih ⟨1, by simp⟩
      refine absurd (ones (p - 1)) ?_
      rwa [Nat.cast_sub pos, CharP.cast_eq_zero, Nat.cast_one, zero_sub]
  have both {a : R} (ha : a ≠ 0) (h : IsSquare a) (h' : IsSquare (-a)) : False := by
    refine nosq ?_
    have := h'.div h
    rwa [neg_div, div_self ha] at this
  have one (a : R) : IsSquare a ∨ IsSquare (-a) := by
    obtain ⟨u, v, ha, h⟩ := root a 0
    rcases mul_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left two_ne_zero) with rfl | rfl
    · exact .inr ⟨v, by rw [ha]; ring⟩
    · exact .inl ⟨u, by rw [ha]; ring⟩
  refine ⟨⟨char, nosq, ⟨i, hi, gen i hi⟩, deg⟩, fun a ha =>
    ⟨one a, fun h => both ha h.1 h.2⟩, ?_, ?_⟩
  · classical
    let o : LinearOrder R :=
      { le := fun x y => IsSquare (y - x)
        le_refl := fun x => ⟨0, by simp⟩
        le_trans := fun x y z h k => by
          have := add h k
          rwa [show y - x + (z - y) = z - x by ring] at this
        le_antisymm := fun x y h k => by
          by_contra ne
          exact both (sub_ne_zero.mpr (Ne.symm ne)) h (by rwa [neg_sub])
        le_total := fun x y => by
          have := one (y - x)
          rwa [neg_sub] at this
        toDecidableLE := fun _ _ => Classical.propDecidable _ }
    have le (x y : R) : x ≤ y ↔ IsSquare (y - x) := Iff.rfl
    have ordered : IsOrderedAddMonoid R :=
      { add_le_add_left := fun x y h z => by
          rw [le] at h ⊢
          rwa [add_sub_add_right_eq_sub] }
    have zeroOne : ZeroLEOneClass R := ⟨(le 0 1).mpr ⟨1, by simp⟩⟩
    refine ⟨o, IsStrictOrderedRing.of_mul_pos fun a b ha hb => ?_, le⟩
    refine lt_of_le_of_ne ((le _ _).mpr ?_) (mul_ne_zero ha.ne' hb.ne').symm
    have sa := (le _ _).mp ha.le
    have sb := (le _ _).mp hb.le
    rw [sub_zero] at sa sb ⊢
    exact sa.mul sb
  · intro o ring x y
    constructor
    · intro h
      refine (one (y - x)).elim id fun k => ?_
      have low : 0 ≤ -(y - x) := k.nonneg
      have : y - x = 0 := le_antisymm (neg_nonneg.mp low) (sub_nonneg.mpr h)
      exact this ▸ ⟨0, by simp⟩
    · exact fun h => sub_nonneg.mp h.nonneg

end step5
end Arche.Lessons.InfiniteGalois.RealClosed
