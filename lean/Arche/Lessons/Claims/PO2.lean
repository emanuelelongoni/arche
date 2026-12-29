import Mathlib

/-!
Certificates for claims of the inquiry on polynomials (batch PO2).
-/

namespace Arche.Lessons.Claims.PO2

open Polynomial
open scoped Pointwise

/-! ## A polynomial that breaks a thousand times -/

/-- The product `(t - 1)(t - 2) ⋯ (t - 1000)`. -/
noncomputable def gZ : ℤ[X] := ∏ k ∈ Finset.range 1000, (X - C ((k : ℤ) + 1))

lemma gZ_monic : gZ.Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

lemma gZ_natDegree : gZ.natDegree = 1000 := by
  unfold gZ
  rw [natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

lemma one_add_gZ_monic : (1 + gZ).Monic := by
  apply gZ_monic.add_of_right
  rw [degree_one, degree_eq_natDegree gZ_monic.ne_zero, gZ_natDegree]
  exact_mod_cast (by norm_num : (0 : ℕ) < 1000)

lemma not_square_mod :
    ¬ IsSquare ((1 + ∏ k ∈ Finset.range 1000, ((1003 : ZMod 1009) - ((k : ZMod 1009) + 1)))) := by
  have h0 : (1 + ∏ k ∈ Finset.range 1000, ((1003 : ZMod 1009) - ((k : ZMod 1009) + 1))) = 708 := by
    decide +kernel
  have h2 : (708 : ZMod 1009) ≠ 0 := by decide +kernel
  have h3 : ¬ (708 : ZMod 1009) ^ (1009 / 2) = 1 := by decide +kernel
  have : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
  rw [h0, ZMod.euler_criterion 1009 h2]
  exact h3

lemma not_square_int (h : ℤ[X]) : h * h ≠ 1 + gZ := by
  intro e
  apply not_square_mod
  refine ⟨(h.map (Int.castRingHom (ZMod 1009))).eval 1003, ?_⟩
  have := congrArg (fun q : ℤ[X] => (q.map (Int.castRingHom (ZMod 1009))).eval 1003) e
  simp only [Polynomial.map_mul, eval_mul, Polynomial.map_add, Polynomial.map_one, eval_add,
    eval_one] at this
  rw [this]
  unfold gZ
  simp [Polynomial.map_prod, eval_prod]

lemma not_square_rat (h : ℚ[X]) : h ^ 2 ≠ (1 + gZ).map (Int.castRingHom ℚ) := by
  intro e
  have hd : h ∣ (1 + gZ).map (algebraMap ℤ ℚ) := by
    rw [algebraMap_int_eq, ← e]
    exact dvd_pow_self h two_ne_zero
  obtain ⟨h', hh'⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ one_add_gZ_monic hd
  rw [algebraMap_int_eq] at hh'
  have hlc : h.leadingCoeff ^ 2 = 1 := by
    rw [← leadingCoeff_pow, e, (one_add_gZ_monic.map _).leadingCoeff]
  rcases sq_eq_one_iff.1 hlc with h1 | h1
  · rw [h1, C_1, mul_one] at hh'
    apply not_square_int h'
    apply map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [Polynomial.map_mul, hh', ← e, sq]
  · rw [h1, C_neg, C_1, mul_neg, mul_one] at hh'
    apply not_square_int h'
    apply map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [Polynomial.map_mul, ← e, sq, ← hh', neg_mul_neg]

/-- breaks-a-thousand-times -/
theorem breaks_a_thousand_times :
    Irreducible (X ^ 2 - C (1 + algebraMap ℚ[X] (RatFunc ℚ) (gZ.map (Int.castRingHom ℚ))) :
      (RatFunc ℚ)[X]) ∧
    (∀ t : ℕ, 1 ≤ t → t ≤ 1000 →
      ¬ Irreducible (X ^ 2 - C (1 + (gZ.map (Int.castRingHom ℚ)).eval (t : ℚ)) : ℚ[X])) := by
  constructor
  · apply irreducible_X_pow_sub_C_of_prime Nat.prime_two
    intro b hb
    have hF : (1 + algebraMap ℚ[X] (RatFunc ℚ) (gZ.map (Int.castRingHom ℚ)))
        = algebraMap ℚ[X] (RatFunc ℚ) ((1 + gZ).map (Int.castRingHom ℚ)) := by
      rw [Polynomial.map_add, Polynomial.map_one, map_add, map_one]
    rw [hF] at hb
    have hint : IsIntegral ℚ[X] b := by
      refine IsIntegral.of_pow two_pos ?_
      rw [hb]
      exact isIntegral_algebraMap
    obtain ⟨h, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
    rw [← map_pow] at hb
    exact not_square_rat h (IsFractionRing.injective ℚ[X] (RatFunc ℚ) hb)
  · intro t h1 h2 hirr
    have h0 : (gZ.map (Int.castRingHom ℚ)).eval (t : ℚ) = 0 := by
      unfold gZ
      rw [Polynomial.map_prod, eval_prod]
      apply Finset.prod_eq_zero (i := t - 1) (Finset.mem_range.2 (by omega))
      have : ((t - 1 : ℕ) : ℚ) + 1 = t := by
        rw [Nat.cast_sub h1]
        push_cast
        ring
      simp [this]
    rw [h0, add_zero] at hirr
    have e : (X ^ 2 - C 1 : ℚ[X]) = (X - C 1) * (X + C 1) := by
      rw [C_1]; ring
    rw [e] at hirr
    rcases hirr.isUnit_or_isUnit rfl with h | h
    · exact not_isUnit_X_sub_C 1 h
    · have : (X + C 1 : ℚ[X]) = X - C (-1) := by rw [C_neg, sub_neg_eq_add]
      rw [this] at h
      exact not_isUnit_X_sub_C _ h

/-! ## The share of the quadratics with a rational zero -/

lemma int_root (b c : ℤ) (r : ℚ) (h : r ^ 2 + b * r + c = 0) :
    ∃ z : ℤ, z ^ 2 + b * z + c = 0 := by
  have hint : IsIntegral ℤ r := by
    refine ⟨X ^ 2 + C b * X + C c, by monicity!, ?_⟩
    rw [eval₂_add, eval₂_add, eval₂_mul, eval₂_X_pow, eval₂_C, eval₂_X, eval₂_C]
    simpa only [algebraMap_int_eq, eq_intCast] using h
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  refine ⟨z, ?_⟩
  rw [← hz] at h
  simp only [algebraMap_int_eq, eq_intCast] at h
  exact_mod_cast h

lemma sum_card_divisors_le (N : ℕ) (hN : 1 ≤ N) :
    ((∑ n ∈ Finset.Ioc 0 N, n.divisors.card : ℕ) : ℝ) ≤ N * (1 + Real.log N) := by
  have h1 : ∑ n ∈ Finset.Ioc 0 N, n.divisors.card = ∑ d ∈ Finset.Ioc 0 N, N / d := by
    have e1 : ∀ n ∈ Finset.Ioc 0 N, n.divisors.card
        = ∑ d ∈ Finset.Ioc 0 N, if d ∣ n then 1 else 0 := by
      intro n hn
      rw [Finset.mem_Ioc] at hn
      rw [← Finset.card_filter]
      congr 1
      ext d
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨hd, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn.1, le_trans (Nat.le_of_dvd hn.1 hd) hn.2⟩, hd⟩
      · rintro ⟨_, hd⟩
        exact ⟨hd, by omega⟩
    rw [Finset.sum_congr rfl e1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.card_filter, Nat.Ioc_filter_dvd_card_eq_div]
  rw [h1]
  push_cast
  calc ∑ d ∈ Finset.Ioc 0 N, ((N / d : ℕ) : ℝ)
      ≤ ∑ d ∈ Finset.Ioc 0 N, (N : ℝ) * (d : ℝ)⁻¹ := by
        refine Finset.sum_le_sum fun d _ => ?_
        rw [← div_eq_mul_inv]
        exact Nat.cast_div_le
    _ = N * (harmonic N : ℝ) := by
        rw [← Finset.mul_sum, harmonic_eq_sum_Icc]
        push_cast
        rfl
    _ ≤ N * (1 + Real.log N) := by
        gcongr
        exact harmonic_le_one_add_log N

/-- share-of-quadratics -/
theorem share_of_quadratics (N : ℕ) (hN : 1 ≤ N) :
    (({bc : ℤ × ℤ | bc.1 ∈ Set.Icc (-(N : ℤ)) N ∧ bc.2 ∈ Set.Icc (-(N : ℤ)) N ∧
        ∃ r : ℚ, r ^ 2 + bc.1 * r + bc.2 = 0}).ncard : ℝ)
      ≤ 2 * N + 1 + 4 * N * (1 + Real.log N) := by
  classical
  set A : Finset (ℤ × ℤ) := (Finset.Icc (-(N : ℤ)) N).image (fun b => (b, (0 : ℤ)))
  set D : Finset (Σ _ : ℕ, ℕ) := (Finset.Ioc 0 N).sigma (fun n => n.divisors)
  set f : (Σ _ : ℕ, ℕ) × (Bool × Bool) → ℤ × ℤ := fun x =>
    let c : ℤ := if x.2.1 then (x.1.1 : ℤ) else -(x.1.1 : ℤ)
    let r : ℤ := if x.2.2 then (x.1.2 : ℤ) else -(x.1.2 : ℤ)
    (-(r + c / r), c)
  set B : Finset (ℤ × ℤ) := (D ×ˢ (Finset.univ : Finset (Bool × Bool))).image f
  have hsub : {bc : ℤ × ℤ | bc.1 ∈ Set.Icc (-(N : ℤ)) N ∧ bc.2 ∈ Set.Icc (-(N : ℤ)) N ∧
        ∃ r : ℚ, r ^ 2 + bc.1 * r + bc.2 = 0} ⊆ ((A ∪ B : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
    rintro ⟨b, c⟩ ⟨hb, hc, r, hr⟩
    rw [Finset.coe_union]
    by_cases h0 : c = 0
    · left
      simp only [A, Finset.coe_image, Set.mem_image]
      exact ⟨b, by simpa using hb, by rw [h0]⟩
    · right
      obtain ⟨z, hz⟩ := int_root b c r hr
      have hcz : c = z * (-z - b) := by linear_combination hz
      have hz0 : z ≠ 0 := by
        rintro rfl
        exact h0 (by rw [hcz, zero_mul])
      simp only [B, Finset.coe_image, Set.mem_image]
      refine ⟨(⟨c.natAbs, z.natAbs⟩, (decide (0 ≤ c), decide (0 ≤ z))), ?_, ?_⟩
      · simp only [Finset.coe_product, Set.mem_prod, Finset.coe_univ, Set.mem_univ, and_true, D,
          Finset.mem_coe, Finset.mem_sigma, Finset.mem_Ioc, Nat.mem_divisors]
        simp only [Set.mem_Icc] at hc
        refine ⟨⟨by omega, by omega⟩, ?_, by omega⟩
        exact Int.natAbs_dvd_natAbs.2 ⟨_, hcz⟩
      · have hc' : (if decide (0 ≤ c) = true then (c.natAbs : ℤ) else -(c.natAbs : ℤ)) = c := by
          simp only [decide_eq_true_eq]
          split <;> omega
        have hz' : (if decide (0 ≤ z) = true then (z.natAbs : ℤ) else -(z.natAbs : ℤ)) = z := by
          simp only [decide_eq_true_eq]
          split <;> omega
        have hq : c / z = -z - b := by
          rw [hcz, Int.mul_ediv_cancel_left _ hz0]
        simp only [f, hc', hz', hq, Prod.mk.injEq, and_true]
        ring
  have hcard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at hcard
  have hA : A.card ≤ 2 * N + 1 := by
    refine le_trans Finset.card_image_le ?_
    rw [Int.card_Icc]
    omega
  have hB : B.card ≤ 4 * ∑ n ∈ Finset.Ioc 0 N, n.divisors.card := by
    refine le_trans Finset.card_image_le ?_
    rw [Finset.card_product]
    simp only [D, Finset.card_sigma, Finset.card_univ, Fintype.card_prod, Fintype.card_bool]
    omega
  have h2 := le_trans hcard (le_trans (Finset.card_union_le A B) (add_le_add hA hB))
  have h3 := sum_card_divisors_le N hN
  refine le_trans (Nat.cast_le.2 h2) ?_
  push_cast at h3 ⊢
  linarith

/-! ## Most of them hold -/

/-- The polynomial `X ^ n + a (n-1) X ^ (n-1) + ⋯ + a 0`. -/
noncomputable def poly {R : Type*} [CommRing R] {n : ℕ} (a : Fin n → R) : R[X] :=
  X ^ n + ∑ i : Fin n, C (a i) * X ^ (i : ℕ)

section
variable {R : Type*} [CommRing R] {n : ℕ}

lemma poly_coeff (a : Fin n → R) (i : Fin n) : (poly a).coeff i = a i := by
  unfold poly
  rw [coeff_add, coeff_X_pow, ite_eq_right (by omega), zero_add, finsetSum_coeff]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [coeff_C_mul_X_pow, ite_eq_right (fun h => hj (Fin.ext h.symm))]
  · simp

lemma poly_tail_degree (a : Fin n → R) : (∑ i : Fin n, C (a i) * X ^ (i : ℕ)).degree < (n : WithBot ℕ) :=
  degree_sum_fin_lt a

lemma poly_monic (a : Fin n → R) : (poly a).Monic :=
  monic_X_pow_add (poly_tail_degree a)

lemma poly_natDegree [Nontrivial R] (a : Fin n → R) : (poly a).natDegree = n := by
  apply natDegree_eq_of_degree_eq_some
  unfold poly
  rw [degree_add_eq_left_of_degree_lt, degree_X_pow]
  rw [degree_X_pow]
  exact poly_tail_degree a

lemma poly_map {S : Type*} [CommRing S] (f : R →+* S) (a : Fin n → R) :
    (poly a).map f = poly (fun i => f (a i)) := by
  simp [poly, Polynomial.map_add, Polynomial.map_sum, Polynomial.map_mul]

lemma poly_of_monic (q : R[X]) (hq : q.Monic) (hd : q.natDegree = n) :
    poly (fun i : Fin n => q.coeff i) = q := by
  conv_rhs => rw [hq.as_sum, hd]
  unfold poly
  rw [Fin.sum_univ_eq_sum_range (fun i => C (q.coeff i) * X ^ i)]

end

/-- Among the monic polynomials of degree `n` modulo `p`, at least one in `2 n` is irreducible. -/
lemma many_irreducible (p n : ℕ) [Fact p.Prime] (hp : 3 ≤ p) (hn : 1 ≤ n) :
    p ^ n ≤ 2 * n * Nat.card {a : Fin n → ZMod p // Irreducible (poly a)} := by
  classical
  have hn0 : n ≠ 0 := by omega
  let F := GaloisField p n
  have : Fintype F := Fintype.ofFinite F
  have hF : Fintype.card F = p ^ n := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p n hn0
  have hfr : Module.finrank (ZMod p) F = n := GaloisField.finrank p hn0
  have hint : ∀ x : F, IsIntegral (ZMod p) x := fun x => IsIntegral.of_finite _ x
  set good : Finset F := Finset.univ.filter (fun x => (minpoly (ZMod p) x).natDegree = n)
  set bad : Finset F := Finset.univ.filter (fun x => (minpoly (ZMod p) x).natDegree ≠ n)
  have hsplit : good.card + bad.card = p ^ n := by
    rw [← hF, ← Finset.card_univ]
    exact Finset.card_filter_add_card_filter_not _
  have hbad : bad ⊆ (Finset.Ico 1 n).biUnion
      (fun d => Finset.univ.filter (fun x : F => x ^ (p ^ d) = x)) := by
    intro x hx
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hle : (minpoly (ZMod p) x).natDegree ≤ n := le_of_le_of_eq (minpoly.natDegree_le x) hfr
    have hpos : 0 < (minpoly (ZMod p) x).natDegree := minpoly.natDegree_pos (hint x)
    simp only [Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨(minpoly (ZMod p) x).natDegree, ⟨hpos, lt_of_le_of_ne hle hx⟩, ?_⟩
    let K := IntermediateField.adjoin (ZMod p) {x}
    have : Fintype K := Fintype.ofFinite K
    have hK : Fintype.card K = p ^ (minpoly (ZMod p) x).natDegree := by
      rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod p),
        Nat.card_zmod, IntermediateField.adjoin.finrank (hint x)]
    have := FiniteField.pow_card (⟨x, IntermediateField.mem_adjoin_simple_self (ZMod p) x⟩ : K)
    rw [hK] at this
    have := congrArg (fun y : K => (y : F)) this
    simpa using this
  have hroots : ∀ d, 1 ≤ d → (Finset.univ.filter (fun x : F => x ^ (p ^ d) = x)).card ≤ p ^ d := by
    intro d hd
    have h1 : 1 < p ^ d := Nat.one_lt_pow (by omega) (by omega)
    have h0 : (X ^ (p ^ d) - X : F[X]) ≠ 0 := Polynomial.X_pow_sub_X_ne_zero h1
    have hsub : (Finset.univ.filter (fun x : F => x ^ (p ^ d) = x))
        ⊆ (X ^ (p ^ d) - X : F[X]).roots.toFinset := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [Multiset.mem_toFinset, mem_roots h0]
      simp [hx]
    refine le_trans (Finset.card_le_card hsub) ?_
    refine le_trans (Multiset.toFinset_card_le _) (le_trans (card_roots' _) ?_)
    rw [Polynomial.natDegree_X_pow_sub_X h1]
  have hgeom : ∀ m, 1 ≤ m → 2 * (∑ d ∈ Finset.Ico 1 m, p ^ d) ≤ p ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Finset.sum_Ico_succ_top hm, pow_succ]
      have : p ^ m * 3 ≤ p ^ m * p := Nat.mul_le_mul_left _ hp
      omega
  have hbadc : 2 * bad.card ≤ p ^ n := by
    refine le_trans (Nat.mul_le_mul_left 2 ?_) (hgeom n hn)
    refine le_trans (Finset.card_le_card hbad) (le_trans Finset.card_biUnion_le ?_)
    exact Finset.sum_le_sum fun d hd => hroots d (Finset.mem_Ico.1 hd).1
  set φ : F → (Fin n → ZMod p) := fun x i => (minpoly (ZMod p) x).coeff i
  have hφ : ∀ x ∈ good, poly (φ x) = minpoly (ZMod p) x := by
    intro x hx
    simp only [good, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact poly_of_monic _ (minpoly.monic (hint x)) hx
  have himg : good.card ≤ n * (good.image φ).card := by
    apply Finset.card_le_mul_card_image
    intro a ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 ha
    have h0 : (poly (φ y)).map (algebraMap (ZMod p) F) ≠ 0 := ((poly_monic _).map _).ne_zero
    have hsub : good.filter (fun x => φ x = φ y)
        ⊆ ((poly (φ y)).map (algebraMap (ZMod p) F)).roots.toFinset := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [Multiset.mem_toFinset, mem_roots h0, IsRoot.def, eval_map, ← aeval_def, ← hx.2,
        hφ x hx.1]
      exact minpoly.aeval _ _
    refine le_trans (Finset.card_le_card hsub) ?_
    refine le_trans (Multiset.toFinset_card_le _) (le_trans (card_roots' _) ?_)
    refine le_trans natDegree_map_le ?_
    rw [poly_natDegree]
  have hI : (good.image φ).card ≤ Nat.card {a : Fin n → ZMod p // Irreducible (poly a)} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    apply Finset.card_le_card
    intro a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [hφ x hx]
    exact minpoly.irreducible (hint x)
  have h2 : good.card ≤ n * Nat.card {a : Fin n → ZMod p // Irreducible (poly a)} :=
    le_trans himg (Nat.mul_le_mul_left n hI)
  rw [mul_assoc]
  omega

/-- The list `a` of whole numbers gives a product of two rational polynomials of smaller degree. -/
def Splits {n : ℕ} (a : Fin n → ℕ) : Prop :=
  ∃ g h : ℚ[X], g.natDegree < n ∧ h.natDegree < n ∧ g * h = poly (fun i => (a i : ℚ))

lemma not_irreducible_mod {n : ℕ} (a : Fin n → ℕ) (ha : Splits a) (p : ℕ) [Fact p.Prime] :
    ¬ Irreducible (poly (fun i => (a i : ZMod p))) := by
  obtain ⟨g, h, hg, hh, e⟩ := ha
  intro hirr
  set P : ℤ[X] := poly (fun i => (a i : ℤ)) with hP
  have hPQ : P.map (algebraMap ℤ ℚ) = poly (fun i => (a i : ℚ)) := by
    rw [hP, poly_map]
    simp
  have hm : (g * h).Monic := e ▸ poly_monic _
  have hg0 : g ≠ 0 := fun h0 => hm.ne_zero (by rw [h0, zero_mul])
  have hh0 : h ≠ 0 := fun h0 => hm.ne_zero (by rw [h0, mul_zero])
  have hgd : g ∣ P.map (algebraMap ℤ ℚ) := by rw [hPQ, ← e]; exact dvd_mul_right _ _
  have hhd : h ∣ P.map (algebraMap ℤ ℚ) := by rw [hPQ, ← e]; exact dvd_mul_left _ _
  obtain ⟨g', hg'⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ (poly_monic _) hgd
  obtain ⟨h', hh'⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ (poly_monic _) hhd
  have hlc : g.leadingCoeff * h.leadingCoeff = 1 := by
    rw [← leadingCoeff_mul, hm.leadingCoeff]
  have inj : Function.Injective (algebraMap ℤ ℚ) := by
    rw [algebraMap_int_eq]; exact Int.cast_injective
  have hgh : g' * h' = P := by
    apply map_injective (algebraMap ℤ ℚ) inj
    rw [Polynomial.map_mul, hPQ, ← e]
    conv_rhs => rw [← hg', ← hh']
    rw [mul_mul_mul_comm, ← C_mul, hlc, C_1, mul_one]
  have hdg : g'.natDegree = g.natDegree := by
    conv_rhs => rw [← hg']
    rw [natDegree_mul_C (leadingCoeff_ne_zero.2 hg0), natDegree_map_eq_of_injective inj]
  have hdh : h'.natDegree = h.natDegree := by
    conv_rhs => rw [← hh']
    rw [natDegree_mul_C (leadingCoeff_ne_zero.2 hh0), natDegree_map_eq_of_injective inj]
  set f := Int.castRingHom (ZMod p)
  have hmod : g'.map f * h'.map f = poly (fun i => (a i : ZMod p)) := by
    rw [← Polynomial.map_mul, hgh, hP, poly_map]
    simp [f]
  have hsum : (g'.map f).natDegree + (h'.map f).natDegree = n := by
    have hm' := poly_monic (fun i => (a i : ZMod p))
    rw [← natDegree_mul, hmod, poly_natDegree]
    · exact fun h0 => hm'.ne_zero (by rw [← hmod, h0, zero_mul])
    · exact fun h0 => hm'.ne_zero (by rw [← hmod, h0, mul_zero])
  have h1 : (g'.map f).natDegree ≤ g'.natDegree := natDegree_map_le
  have h2 : (h'.map f).natDegree ≤ h'.natDegree := natDegree_map_le
  rcases hirr.isUnit_or_isUnit hmod.symm with hu | hu
  · have := natDegree_eq_zero_of_isUnit hu
    omega
  · have := natDegree_eq_zero_of_isUnit hu
    omega

lemma card_fiber (M q : ℕ) [NeZero M] (z : ZMod M) :
    (Finset.univ.filter (fun x : Fin (q * M) => ((x : ℕ) : ZMod M) = z)).card = q := by
  have e : (Finset.univ.filter (fun x : Fin (q * M) => ((x : ℕ) : ZMod M) = z))
      = Finset.univ.image (fun j : Fin q =>
          (⟨(j : ℕ) * M + z.val, by
            have h1 := ZMod.val_lt z
            have h2 : ((j : ℕ) + 1) * M ≤ q * M := Nat.mul_le_mul_right M j.isLt
            rw [add_mul, one_mul] at h2
            omega⟩ : Fin (q * M))) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hx
      refine ⟨⟨(x : ℕ) / M, ?_⟩, ?_⟩
      · rw [Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (NeZero.ne M))]
        exact x.isLt
      · apply Fin.ext
        have : z.val = (x : ℕ) % M := by rw [← hx, ZMod.val_natCast]
        simp only [this]
        exact Nat.div_add_mod' _ _
    · rintro ⟨j, rfl⟩
      simp
  rw [e, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro i j h
  have h' := congrArg Fin.val h
  simp only at h'
  exact Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (NeZero.ne M)) (by omega))

lemma card_lift (M q n : ℕ) [NeZero M] (B : Finset (Fin n → ZMod M)) :
    (Finset.univ.filter (fun a : Fin n → Fin (q * M) =>
      (fun i => ((a i : ℕ) : ZMod M)) ∈ B)).card = q ^ n * B.card := by
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun a : Fin n → Fin (q * M) => fun i => ((a i : ℕ) : ZMod M)) (t := B)]
  · rw [mul_comm (q ^ n)]
    refine Finset.sum_const_nat fun b hb => ?_
    have e : ((Finset.univ.filter (fun a : Fin n → Fin (q * M) =>
          (fun i => ((a i : ℕ) : ZMod M)) ∈ B)).filter
            (fun a => (fun i => ((a i : ℕ) : ZMod M)) = b))
        = Fintype.piFinset (fun i => Finset.univ.filter
            (fun x : Fin (q * M) => ((x : ℕ) : ZMod M) = b i)) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · rintro ⟨_, h⟩ i
        exact congrFun h i
      · intro h
        have h' : (fun i => ((a i : ℕ) : ZMod M)) = b := funext h
        exact ⟨h' ▸ hb, h'⟩
    rw [e, Fintype.card_piFinset]
    simp [card_fiber]
  · intro a ha
    simpa using ha

lemma count_bound (n k q : ℕ) (hn : 1 ≤ n) (p : Fin k → ℕ) [∀ i, Fact (p i).Prime]
    (hp : ∀ i, 3 ≤ p i) (hcop : Pairwise (Function.onFun Nat.Coprime p)) :
    (Nat.card {a : Fin n → Fin (q * ∏ i, p i) // Splits (fun j => (a j : ℕ))} : ℝ)
      ≤ ((q * ∏ i, p i : ℕ) : ℝ) ^ n * (1 - 1 / (2 * n)) ^ k := by
  classical
  set M := ∏ i, p i with hM
  have : NeZero M := ⟨Finset.prod_ne_zero_iff.2 fun i _ => (Fact.out : (p i).Prime).ne_zero⟩
  let e : ZMod M ≃+* ((i : Fin k) → ZMod (p i)) := ZMod.prodEquivPi p hcop
  set E : (Fin n → ZMod M) ≃ ((i : Fin k) → Fin n → ZMod (p i)) :=
    (Equiv.piCongrRight (fun _ : Fin n => e.toEquiv)).trans (Equiv.piComm _) with hE
  set S : (i : Fin k) → Finset (Fin n → ZMod (p i)) :=
    fun i => Finset.univ.filter (fun b => ¬ Irreducible (poly b))
  set B : Finset (Fin n → ZMod M) := Finset.univ.filter (fun c => ∀ i, E c i ∈ S i) with hB
  have hBc : B.card = ∏ i, (S i).card := by
    rw [← Fintype.card_piFinset]
    refine Finset.card_equiv E fun c => ?_
    simp [hB, Fintype.mem_piFinset]
  have hle : Nat.card {a : Fin n → Fin (q * M) // Splits (fun j => (a j : ℕ))}
      ≤ q ^ n * B.card := by
    rw [← card_lift M q n B, Nat.card_eq_fintype_card, Fintype.card_subtype]
    apply Finset.card_le_card
    intro a ha
    rw [Finset.mem_filter] at ha ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [hB, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun i => ?_⟩
    have : E (fun j => (((a j : ℕ)) : ZMod M)) i = fun j => (((a j : ℕ)) : ZMod (p i)) := by
      funext j
      show e (((a j : ℕ)) : ZMod M) i = _
      rw [map_natCast]
      rfl
    rw [this]
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact not_irreducible_mod _ ha.2 (p i)
  have hS : ∀ i, ((S i).card : ℝ) ≤ (p i : ℝ) ^ n * (1 - 1 / (2 * n)) := by
    intro i
    have h1 := many_irreducible (p i) n (hp i) hn
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h1
    have h2 : (Finset.univ.filter (fun a : Fin n → ZMod (p i) => Irreducible (poly a))).card
        + (S i).card = p i ^ n := by
      rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fun,
        ZMod.card, Fintype.card_fin]
    have hnr : (0 : ℝ) < 2 * n := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have h1' : (p i : ℝ) ^ n ≤ 2 * n *
        ((Finset.univ.filter (fun a : Fin n → ZMod (p i) => Irreducible (poly a))).card : ℝ) := by
      exact_mod_cast h1
    have h2' : ((Finset.univ.filter (fun a : Fin n → ZMod (p i) => Irreducible (poly a))).card : ℝ)
        + ((S i).card : ℝ) = (p i : ℝ) ^ n := by exact_mod_cast h2
    have h3 : (p i : ℝ) ^ n / (2 * n) ≤
        ((Finset.univ.filter (fun a : Fin n → ZMod (p i) => Irreducible (poly a))).card : ℝ) := by
      rw [div_le_iff₀ hnr]
      linarith
    have h4 : (p i : ℝ) ^ n * (1 - 1 / (2 * n)) = (p i : ℝ) ^ n - (p i : ℝ) ^ n / (2 * n) := by
      ring
    linarith
  have hprod : (B.card : ℝ) ≤ (M : ℝ) ^ n * (1 - 1 / (2 * n)) ^ k := by
    rw [hBc]
    push_cast
    refine le_trans (Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => hS i)) ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_pow, hM]
    push_cast
    exact le_rfl
  calc (Nat.card {a : Fin n → Fin (q * M) // Splits (fun j => (a j : ℕ))} : ℝ)
      ≤ (q : ℝ) ^ n * (B.card : ℝ) := by exact_mod_cast hle
    _ ≤ (q : ℝ) ^ n * ((M : ℝ) ^ n * (1 - 1 / (2 * n)) ^ k) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = _ := by push_cast; ring

/-- most-hold -/
theorem most_hold (n : ℕ) (hn : 1 ≤ n) :
    Filter.Tendsto (fun N : ℕ =>
      (Nat.card {a : Fin n → Fin N //
        ∃ g h : ℚ[X], g.natDegree < n ∧ h.natDegree < n ∧
          g * h = X ^ n + ∑ i : Fin n, C ((a i : ℕ) : ℚ) * X ^ (i : ℕ)} : ℝ) / (N : ℝ) ^ n)
      Filter.atTop (nhds 0) := by
  change Filter.Tendsto (fun N : ℕ =>
    (Nat.card {a : Fin n → Fin N // Splits (fun j => (a j : ℕ))} : ℝ) / (N : ℝ) ^ n)
      Filter.atTop (nhds 0)
  set θ : ℝ := 1 - 1 / (2 * n) with hθ
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hθ0 : 0 ≤ θ := by
    have : 1 / (2 * (n : ℝ)) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    rw [hθ]; linarith
  have hθ1 : θ < 1 := by
    have : 0 < 1 / (2 * (n : ℝ)) := by
      apply div_pos one_pos; linarith
    rw [hθ]; linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htend : Filter.Tendsto (fun k : ℕ => (2 : ℝ) ^ n * θ ^ k) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).const_mul ((2 : ℝ) ^ n)
  obtain ⟨k, hk⟩ := (htend.eventually_lt_const hε).exists
  have hinf : ({q : ℕ | q.Prime} \ {2}).Infinite :=
    Nat.infinite_setOfPred_prime.sdiff (Set.finite_singleton 2)
  let p : Fin k → ℕ := fun i => hinf.natEmbedding _ i
  have hpmem : ∀ i, (p i).Prime ∧ p i ≠ 2 := fun i => by
    have := (hinf.natEmbedding _ i).2
    exact ⟨this.1, by simpa using this.2⟩
  have : ∀ i, Fact (p i).Prime := fun i => ⟨(hpmem i).1⟩
  have hp3 : ∀ i, 3 ≤ p i := fun i => by
    have := (hpmem i).1.two_le
    have := (hpmem i).2
    omega
  have hinj : Function.Injective p := fun i j h =>
    Fin.ext ((hinf.natEmbedding _).injective (Subtype.ext h))
  have hcop : Pairwise (Function.onFun Nat.Coprime p) := fun i j hij =>
    (Nat.coprime_primes (hpmem i).1 (hpmem j).1).2 (fun h => hij (hinj h))
  set M := ∏ i, p i with hM
  have hM0 : 0 < M := Finset.prod_pos fun i _ => (hpmem i).1.pos
  refine ⟨M, fun N hN => ?_⟩
  set q := N / M + 1 with hq
  have h1 : N ≤ q * M := by
    have := Nat.lt_div_mul_add (a := N) hM0
    rw [hq, add_mul, one_mul]; omega
  have h2 : q * M ≤ 2 * N := by
    have := Nat.div_mul_le_self N M
    rw [hq, add_mul, one_mul]; omega
  have hmono : Nat.card {a : Fin n → Fin N // Splits (fun j => (a j : ℕ))}
      ≤ Nat.card {a : Fin n → Fin (q * M) // Splits (fun j => (a j : ℕ))} := by
    refine Nat.card_le_card_of_injective
      (fun a => ⟨fun i => Fin.castLE h1 (a.1 i), by simpa using a.2⟩) ?_
    intro a b h
    apply Subtype.ext
    funext i
    exact Fin.castLE_injective h1 (congrFun (congrArg Subtype.val h) i)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le hM0 hN)
  have hb := count_bound n k q hn p hp3 hcop
  rw [← hM, ← hθ] at hb
  have h3 : (Nat.card {a : Fin n → Fin N // Splits (fun j => (a j : ℕ))} : ℝ)
      ≤ (2 ^ n * θ ^ k) * (N : ℝ) ^ n := by
    refine le_trans (Nat.cast_le.2 hmono) (le_trans hb ?_)
    have : ((q * M : ℕ) : ℝ) ≤ 2 * N := by exact_mod_cast h2
    have h4 : ((q * M : ℕ) : ℝ) ^ n ≤ (2 * (N : ℝ)) ^ n :=
      pow_le_pow_left₀ (by positivity) this n
    refine le_trans (mul_le_mul_of_nonneg_right h4 (pow_nonneg hθ0 k)) (le_of_eq ?_)
    rw [mul_pow]; ring
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  refine lt_of_le_of_lt ?_ hk
  rw [div_le_iff₀ (pow_pos hN0 n)]
  exact h3

/-! ## The zero `-1` of polynomials with coefficients 0 and 1 -/

/-- `1 + X ^ (2m+1) + ∑_{i ∈ S} X ^ (i+1)`. -/
noncomputable def zo (m : ℕ) (S : Finset (Fin (2 * m))) : ℤ[X] :=
  1 + X ^ (2 * m + 1) + ∑ i ∈ S, X ^ ((i : ℕ) + 1)

lemma zo_coeff (m : ℕ) (S : Finset (Fin (2 * m))) (j : ℕ) :
    (zo m S).coeff j = (if j = 0 then 1 else 0) + (if j = 2 * m + 1 then 1 else 0)
      + (if ∃ i ∈ S, (i : ℕ) + 1 = j then 1 else 0) := by
  unfold zo
  rw [coeff_add, coeff_add, coeff_one, coeff_X_pow, finsetSum_coeff]
  congr 1
  split_ifs with h
  · obtain ⟨i, hi, rfl⟩ := h
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      rw [coeff_X_pow, ite_eq_right]
      exact fun h => hb (Fin.ext (by omega))
    · exact fun h => (h hi).elim
  · apply Finset.sum_eq_zero
    intro i hi
    rw [coeff_X_pow, ite_eq_right]
    exact fun hj => h ⟨i, hi, hj.symm⟩

lemma zo_coeff_mid (m : ℕ) (S : Finset (Fin (2 * m))) (i : Fin (2 * m)) :
    (zo m S).coeff ((i : ℕ) + 1) = if i ∈ S then 1 else 0 := by
  rw [zo_coeff, ite_eq_right (by omega), ite_eq_right (by omega), zero_add, zero_add]
  refine if_congr ⟨?_, fun h => ⟨i, h, rfl⟩⟩ rfl rfl
  rintro ⟨b, hb, h⟩
  have : b = i := Fin.ext (by omega)
  exact this ▸ hb

lemma zo_injective (m : ℕ) : Function.Injective (zo m) := by
  intro S T h
  ext i
  have := congrArg (fun q : ℤ[X] => q.coeff ((i : ℕ) + 1)) h
  simp only [zo_coeff_mid] at this
  by_cases h1 : i ∈ S <;> by_cases h2 : i ∈ T <;> simp [h1, h2] at this ⊢

lemma zo_image (m : ℕ) :
    {f : ℤ[X] | f.natDegree = 2 * m + 1 ∧ (∀ j ≤ 2 * m + 1, f.coeff j = 0 ∨ f.coeff j = 1) ∧
      f.coeff 0 = 1 ∧ f.coeff (2 * m + 1) = 1} = Set.range (zo m) := by
  have hhigh : ∀ S j, 2 * m + 1 < j → (zo m S).coeff j = 0 := by
    intro S j hj
    rw [zo_coeff, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right]
    · simp
    · rintro ⟨i, _, h⟩
      omega
  have h0 : ∀ S, (zo m S).coeff 0 = 1 := by
    intro S
    rw [zo_coeff, ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right]
    · simp
    · rintro ⟨i, _, h⟩
      omega
  have htop : ∀ S, (zo m S).coeff (2 * m + 1) = 1 := by
    intro S
    rw [zo_coeff, ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right]
    · simp
    · rintro ⟨i, _, h⟩
      omega
  ext f
  constructor
  · rintro ⟨hd, hc, hf0, hft⟩
    refine ⟨Finset.univ.filter (fun i : Fin (2 * m) => f.coeff ((i : ℕ) + 1) = 1), ?_⟩
    ext j
    rcases lt_trichotomy j (2 * m + 1) with hj | hj | hj
    · rcases Nat.eq_zero_or_pos j with h | h
      · subst h; rw [h0, hf0]
      · obtain ⟨i, rfl⟩ : ∃ i : Fin (2 * m), (i : ℕ) + 1 = j :=
          ⟨⟨j - 1, by omega⟩, by simp only; omega⟩
        rw [zo_coeff_mid]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hc _ hj.le with h | h <;> simp [h]
    · subst hj; rw [htop, hft]
    · rw [hhigh _ _ hj, coeff_eq_zero_of_natDegree_lt (by omega)]
  · rintro ⟨S, rfl⟩
    refine ⟨?_, ?_, h0 S, htop S⟩
    · apply natDegree_eq_of_le_of_coeff_ne_zero
      · exact natDegree_le_iff_coeff_eq_zero.2 fun j hj => hhigh S j hj
      · rw [htop]; exact one_ne_zero
    · intro j hj
      rw [zo_coeff]
      by_cases h1 : j = 0
      · subst h1
        have : ¬ ∃ i ∈ S, (i : ℕ) + 1 = 0 := by simp
        simp
      · by_cases h2 : j = 2 * m + 1
        · have : ¬ ∃ i ∈ S, (i : ℕ) + 1 = j := by
            rintro ⟨i, _, h⟩; omega
          simp [h2]
          right
          intro i _
          omega
        · by_cases h3 : ∃ i ∈ S, (i : ℕ) + 1 = j <;> simp [h1, h2, h3]

lemma card_odd (m : ℕ) :
    (Finset.univ.filter (fun i : Fin (2 * m) => (i : ℕ) % 2 = 1)).card = m := by
  have e : (Finset.univ.filter (fun i : Fin (2 * m) => (i : ℕ) % 2 = 1))
      = Finset.univ.image (fun j : Fin m => (⟨2 * (j : ℕ) + 1, by omega⟩ : Fin (2 * m))) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      exact ⟨⟨(i : ℕ) / 2, by omega⟩, Fin.ext (by simp only; omega)⟩
    · rintro ⟨j, rfl⟩
      simp only
      omega
  rw [e, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro a b h
  have := congrArg Fin.val h
  simp only at this
  exact Fin.ext (by omega)

open scoped symmDiff in
lemma zo_root (m : ℕ) (S : Finset (Fin (2 * m))) :
    (zo m S).eval (-1) = 0 ↔
      (S ∆ (Finset.univ.filter (fun i : Fin (2 * m) => (i : ℕ) % 2 = 1))).card = m := by
  set O := Finset.univ.filter (fun i : Fin (2 * m) => (i : ℕ) % 2 = 1) with hO
  have hOc : O.card = m := card_odd m
  have h1 : (zo m S).eval (-1) = ((S ∩ O).card : ℤ) - ((S \ O).card : ℤ) := by
    have hpow : (-1 : ℤ) ^ (2 * m + 1) = -1 := Odd.neg_one_pow ⟨m, rfl⟩
    unfold zo
    rw [eval_add, eval_add, eval_one, eval_pow, eval_X, hpow, eval_finsetSum,
      add_neg_cancel, zero_add, ← Finset.sum_inter_add_sum_sdiff S O]
    have a : ∑ i ∈ S ∩ O, (X ^ ((i : ℕ) + 1) : ℤ[X]).eval (-1) = ((S ∩ O).card : ℤ) := by
      rw [Finset.cast_card]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_inter, hO, Finset.mem_filter] at hi
      rw [eval_pow, eval_X]
      exact Even.neg_one_pow (Nat.even_iff.2 (by omega))
    have b : ∑ i ∈ S \ O, (X ^ ((i : ℕ) + 1) : ℤ[X]).eval (-1) = -((S \ O).card : ℤ) := by
      rw [Finset.cast_card, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_sdiff, hO, Finset.mem_filter] at hi
      simp only [Finset.mem_univ, true_and] at hi
      rw [eval_pow, eval_X]
      exact Odd.neg_one_pow (Nat.odd_iff.2 (by omega))
    rw [a, b, sub_eq_add_neg]
  have h2 : (S ∆ O).card = (S \ O).card + (O \ S).card := by
    rw [symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  have h3 := Finset.card_sdiff_add_card_inter O S
  rw [Finset.inter_comm] at h3
  rw [h1, h2]
  omega

lemma central_bound (m : ℕ) : m.centralBinom ^ 2 * (3 * m + 1) ≤ 16 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := Nat.succ_mul_centralBinom_succ m
    have key : (m + 1) ^ 2 * ((m + 1).centralBinom ^ 2 * (3 * (m + 1) + 1))
        ≤ (m + 1) ^ 2 * 16 ^ (m + 1) := by
      have e : (m + 1) ^ 2 * ((m + 1).centralBinom ^ 2 * (3 * (m + 1) + 1))
          = 4 * m.centralBinom ^ 2 * ((2 * m + 1) ^ 2 * (3 * m + 4)) := by
        have : (m + 1) ^ 2 * (m + 1).centralBinom ^ 2 = (2 * (2 * m + 1) * m.centralBinom) ^ 2 := by
          rw [← mul_pow, h]
        calc _ = ((m + 1) ^ 2 * (m + 1).centralBinom ^ 2) * (3 * m + 4) := by ring
          _ = _ := by rw [this]; ring
      have poly : (2 * m + 1) ^ 2 * (3 * m + 4) ≤ 4 * (m + 1) ^ 2 * (3 * m + 1) := by
        nlinarith
      rw [e]
      calc 4 * m.centralBinom ^ 2 * ((2 * m + 1) ^ 2 * (3 * m + 4))
          ≤ 4 * m.centralBinom ^ 2 * (4 * (m + 1) ^ 2 * (3 * m + 1)) :=
            Nat.mul_le_mul_left _ poly
        _ = 16 * (m + 1) ^ 2 * (m.centralBinom ^ 2 * (3 * m + 1)) := by ring
        _ ≤ 16 * (m + 1) ^ 2 * 16 ^ m := Nat.mul_le_mul_left _ ih
        _ = (m + 1) ^ 2 * 16 ^ (m + 1) := by ring
    exact Nat.le_of_mul_le_mul_left key (by positivity)

/-- zero-minus-one -/
theorem zero_minus_one (m : ℕ) (hm : 1 ≤ m) :
    let P : Set ℤ[X] := {f | f.natDegree = 2 * m + 1 ∧
      (∀ j ≤ 2 * m + 1, f.coeff j = 0 ∨ f.coeff j = 1) ∧
      f.coeff 0 = 1 ∧ f.coeff (2 * m + 1) = 1};
    P.ncard = 4 ^ m ∧ {f ∈ P | f.eval (-1) = 0}.ncard = (2 * m).choose m ∧
      (((2 * m).choose m : ℕ) : ℝ) < 4 ^ m / Real.sqrt m := by
  intro P
  have hP : P = Set.range (zo m) := zo_image m
  refine ⟨?_, ?_, ?_⟩
  · rw [hP, ← Set.image_univ, Set.ncard_image_of_injective _ (zo_injective m), Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_finset, Fintype.card_fin, pow_mul]
    norm_num
  · set O := Finset.univ.filter (fun i : Fin (2 * m) => (i : ℕ) % 2 = 1) with hO
    have e : {f ∈ P | f.eval (-1) = 0}
        = (fun T => zo m (symmDiff T O)) ''
            ((Finset.univ.powersetCard m : Finset (Finset (Fin (2 * m)))) :
              Set (Finset (Fin (2 * m)))) := by
      ext f
      simp only [hP, Set.mem_ofPred_eq, Set.mem_range, Set.mem_image, Finset.mem_coe,
        Finset.mem_powersetCard, Finset.subset_univ, true_and]
      constructor
      · rintro ⟨⟨S, rfl⟩, h⟩
        rw [zo_root, ← hO] at h
        exact ⟨symmDiff S O, h, by rw [symmDiff_symmDiff_cancel_right]⟩
      · rintro ⟨T, hT, rfl⟩
        refine ⟨⟨_, rfl⟩, ?_⟩
        rw [zo_root, ← hO, symmDiff_symmDiff_cancel_right]
        exact hT
    have inj : Function.Injective (fun T => zo m (symmDiff T O)) :=
      (zo_injective m).comp (symmDiff_left_injective O)
    rw [e, Set.ncard_image_of_injective _ inj, Set.ncard_coe_finset, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
  · have h := central_bound m
    rw [Nat.centralBinom_eq_two_mul_choose] at h
    set c := (2 * m).choose m with hc
    have hc0 : 0 < c := Nat.choose_pos (by omega)
    have h' : c ^ 2 * m < 16 ^ m :=
      lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos hc0 2)) h
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    rw [lt_div_iff₀ (Real.sqrt_pos.2 hm0)]
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [mul_pow, Real.sq_sqrt hm0.le, ← pow_mul, mul_comm m 2, pow_mul]
    have : (4 : ℝ) ^ 2 = 16 := by norm_num
    rw [this]
    exact_mod_cast h'

/-! ## Outlines are added -/

/-- The point of the plane belonging to an exponent. -/
def pt (s : Fin 2 →₀ ℕ) : ℝ × ℝ := ((s 0 : ℝ), (s 1 : ℝ))

/-- The outline: the convex hull of the points of the terms. -/
def outline {K : Type*} [CommSemiring K] (f : MvPolynomial (Fin 2) K) : Set (ℝ × ℝ) :=
  convexHull ℝ (pt '' (f.support : Set (Fin 2 →₀ ℕ)))

lemma pt_add (s t : Fin 2 →₀ ℕ) : pt (s + t) = pt s + pt t := by
  simp [pt]

lemma pt_injective : Function.Injective pt := by
  intro s t h
  simp only [pt, Prod.ext_iff, Nat.cast_inj] at h
  ext i
  fin_cases i
  · exact h.1
  · exact h.2

/-- outlines -/
theorem outlines {K : Type*} [Field K] (f g : MvPolynomial (Fin 2) K) (_hf : f ≠ 0) (_hg : g ≠ 0) :
    outline (f * g) = {w | ∃ u ∈ outline f, ∃ v ∈ outline g, w = u + v} := by
  classical
  have e : {w | ∃ u ∈ outline f, ∃ v ∈ outline g, w = u + v} = outline f + outline g := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_add, eq_comm]
  rw [e]
  unfold outline
  rw [← convexHull_add]
  set A := pt '' (f.support : Set (Fin 2 →₀ ℕ)) with hA
  set B := pt '' (g.support : Set (Fin 2 →₀ ℕ)) with hB
  set W := pt '' ((f * g).support : Set (Fin 2 →₀ ℕ)) with hW
  have hAfin : A.Finite := (Finset.finite_toSet _).image _
  have hBfin : B.Finite := (Finset.finite_toSet _).image _
  have hABfin : (A + B).Finite := hAfin.add hBfin
  have hWfin : W.Finite := (Finset.finite_toSet _).image _
  apply Set.Subset.antisymm
  · apply convexHull_mono
    rintro _ ⟨s, hs, rfl⟩
    have := MvPolynomial.support_mul f g hs
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 this
    rw [pt_add]
    exact Set.add_mem_add (Set.mem_image_of_mem _ ha) (Set.mem_image_of_mem _ hb)
  · have hcomp : IsCompact (convexHull ℝ (A + B)) := hABfin.isCompact_convexHull ℝ
    have hKM := closure_convexHull_extremePoints hcomp (convex_convexHull ℝ (A + B))
    have hext : (convexHull ℝ (A + B)).extremePoints ℝ ⊆ W := by
      intro w hw
      have hwAB : w ∈ A + B := extremePoints_convexHull_subset hw
      obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩ := Set.mem_add.1 hwAB
      have huniq : UniqueAdd f.support g.support a b := by
        intro a' b' ha' hb' hab
        have h1 : pt a + pt b' ∈ convexHull ℝ (A + B) := subset_convexHull ℝ _
          (Set.add_mem_add (Set.mem_image_of_mem _ ha) (Set.mem_image_of_mem _ hb'))
        have h2 : pt a' + pt b ∈ convexHull ℝ (A + B) := subset_convexHull ℝ _
          (Set.add_mem_add (Set.mem_image_of_mem _ ha') (Set.mem_image_of_mem _ hb))
        have hpt : pt a' + pt b' = pt a + pt b := by rw [← pt_add, ← pt_add, hab]
        have hmid : pt a + pt b ∈ openSegment ℝ (pt a + pt b') (pt a' + pt b) := by
          refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
          rw [← smul_add]
          have : pt a + pt b' + (pt a' + pt b) = (pt a + pt b) + (pt a + pt b) := by
            conv_rhs => arg 2; rw [← hpt]
            abel
          rw [this, ← two_smul ℝ (pt a + pt b), smul_smul]
          norm_num
        have hx := hw.2 h1 h2 hmid
        have hb'b : b' = b := pt_injective (add_left_cancel hx)
        subst hb'b
        exact ⟨add_right_cancel hab, rfl⟩
      refine ⟨a + b, ?_, pt_add a b⟩
      rw [Finset.mem_coe, MvPolynomial.mem_support_iff]
      have : (f * g).coeff (a + b) = f.coeff a * g.coeff b :=
        AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd (f := f) (g := g) huniq
      rw [this]
      exact mul_ne_zero (MvPolynomial.mem_support_iff.1 ha) (MvPolynomial.mem_support_iff.1 hb)
    rw [← hKM]
    exact closure_minimal (convexHull_mono hext) (hWfin.isClosed_convexHull ℝ)

/-! ## A coprime triangle does not come apart -/

/-- `X ↦ X T ^ w 0`, `Y ↦ Y T ^ w 1`. -/
noncomputable def wsub {K : Type*} [Field K] (w : Fin 2 → ℕ) :
    MvPolynomial (Fin 2) K →ₐ[K] (MvPolynomial (Fin 2) K)[X] :=
  MvPolynomial.aeval (fun i => C (MvPolynomial.X i) * X ^ w i)

lemma wsub_monomial {K : Type*} [Field K] (w : Fin 2 → ℕ) (s : Fin 2 →₀ ℕ) (c : K) :
    wsub w (MvPolynomial.monomial s c)
      = C (MvPolynomial.monomial s c) * X ^ (w 0 * s 0 + w 1 * s 1) := by
  unfold wsub
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
    Fin.prod_univ_two, MvPolynomial.monomial_eq (s := s),
    Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two]
  rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)[X]]
  simp only [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq, C_mul, C_pow]
  ring

lemma wsub_coeff {K : Type*} [Field K] (w : Fin 2 → ℕ) (f : MvPolynomial (Fin 2) K) (d : ℕ)
    (s : Fin 2 →₀ ℕ) :
    ((wsub w f).coeff d).coeff s = if w 0 * s 0 + w 1 * s 1 = d then f.coeff s else 0 := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial t c =>
    rw [wsub_monomial, coeff_C_mul_X_pow]
    by_cases h : t = s
    · subst h
      by_cases h2 : w 0 * t 0 + w 1 * t 1 = d
      · rw [ite_eq_left h2.symm, ite_eq_left h2]
      · simp [Ne.symm h2, h2]
    · have : (MvPolynomial.monomial t c).coeff s = 0 := by
        classical
        rw [MvPolynomial.coeff_monomial]
        simp [Ne.symm h]
      rw [this, ite_self]
      split_ifs
      · exact this
      · simp
  | add p q hp hq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, _root_.add_apply, hp, hq]
    split_ifs <;> simp

lemma le_wsub_natDegree {K : Type*} [Field K] (w : Fin 2 → ℕ) (f : MvPolynomial (Fin 2) K)
    (s : Fin 2 →₀ ℕ) (hs : f.coeff s ≠ 0) : w 0 * s 0 + w 1 * s 1 ≤ (wsub w f).natDegree := by
  apply le_natDegree_of_ne_zero
  intro h
  have := wsub_coeff w f (w 0 * s 0 + w 1 * s 1) s
  rw [h, AddMonoidAlgebra.coeff_zero, ite_eq_left rfl] at this
  exact hs this.symm

lemma wsub_natDegree_le {K : Type*} [Field K] (w : Fin 2 → ℕ) (f : MvPolynomial (Fin 2) K)
    (n : ℕ) (h : ∀ s, f.coeff s ≠ 0 → w 0 * s 0 + w 1 * s 1 ≤ n) : (wsub w f).natDegree ≤ n := by
  refine natDegree_le_iff_coeff_eq_zero.2 fun d hd => ?_
  refine MvPolynomial.ext _ _ fun s => ?_
  rw [wsub_coeff, AddMonoidAlgebra.coeff_zero]
  split_ifs with h1
  · by_contra h2
    have := h s h2
    omega
  · rfl

lemma wsub_ne_zero {K : Type*} [Field K] (w : Fin 2 → ℕ) (f : MvPolynomial (Fin 2) K) (hf : f ≠ 0) :
    wsub w f ≠ 0 := by
  obtain ⟨s, hs⟩ := MvPolynomial.ne_zero_iff.1 hf
  intro h
  have := wsub_coeff w f (w 0 * s 0 + w 1 * s 1) s
  rw [h, coeff_zero, AddMonoidAlgebra.coeff_zero, ite_eq_left rfl] at this
  exact hs this.symm

/-- The restriction of `f` to the `k`-th axis. -/
noncomputable def axis {K : Type*} [Field K] (k : Fin 2) : MvPolynomial (Fin 2) K →ₐ[K] K[X] :=
  MvPolynomial.aeval (fun i => if i = k then X else 0)

lemma axis_coeff {K : Type*} [Field K] (k : Fin 2) (f : MvPolynomial (Fin 2) K) (n : ℕ) :
    (axis k f).coeff n = f.coeff (Finsupp.single k n) := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial t c =>
    have h : axis k (MvPolynomial.monomial t c)
        = if t = Finsupp.single k (t k) then C c * X ^ (t k) else 0 := by
      unfold axis
      rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
      split_ifs with h
      · rw [Finset.prod_eq_single k]
        · simp
        · intro i _ hi
          have : t i = 0 := by
            rw [h]; simp [hi]
          rw [this, pow_zero]
        · simp
      · obtain ⟨i, hi, hti⟩ : ∃ i, i ≠ k ∧ t i ≠ 0 := by
          by_contra hc
          push Not at hc
          apply h
          ext i
          by_cases hi : i = k
          · subst hi; simp
          · rw [hc i hi]; simp [hi]
        rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
        rw [ite_eq_right hi, zero_pow hti]
    rw [h, MvPolynomial.coeff_monomial]
    by_cases h1 : t = Finsupp.single k (t k)
    · rw [ite_eq_left h1, coeff_C_mul_X_pow]
      have key : Finsupp.single k n = t ↔ n = t k := by
        constructor
        · intro ht
          rw [← ht, Finsupp.single_eq_same]
        · rintro rfl
          exact h1.symm
      exact if_congr key.symm rfl rfl
    · rw [ite_eq_right h1, coeff_zero, ite_eq_right]
      intro ht
      apply h1
      rw [← ht, Finsupp.single_eq_same]
  | add p q hp hq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, _root_.add_apply, hp, hq]

/-- coprime-triangle -/
theorem coprime_triangle {K : Type*} [Field K] (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : Nat.Coprime a b) (f : MvPolynomial (Fin 2) K)
    (hfa : f.coeff (Finsupp.single 0 a) ≠ 0) (hfb : f.coeff (Finsupp.single 1 b) ≠ 0)
    (hf1 : f.coeff 0 ≠ 0)
    (htri : ∀ s ∈ f.support, (s 0 : ℚ) / a + (s 1 : ℚ) / b ≤ 1) :
    ¬ ∃ g h : MvPolynomial (Fin 2) K, f = g * h ∧ 0 < g.totalDegree ∧ 0 < h.totalDegree := by
  rintro ⟨g, h, e, hg, hh⟩
  set w : Fin 2 → ℕ := ![b, a] with hw
  have hw0 : w 0 = b := rfl
  have hw1 : w 1 = a := rfl
  have hf0 : f ≠ 0 := fun h0 => hf1 (by rw [h0]; simp)
  have hg0 : g ≠ 0 := fun h0 => hf0 (by rw [e, h0, zero_mul])
  have hh0 : h ≠ 0 := fun h0 => hf0 (by rw [e, h0, mul_zero])
  have hwf : (wsub w f).natDegree ≤ a * b := by
    refine wsub_natDegree_le w f _ fun s hs => ?_
    have := htri s (MvPolynomial.mem_support_iff.2 hs)
    have ha' : (0 : ℚ) < a := by exact_mod_cast ha
    have hb' : (0 : ℚ) < b := by exact_mod_cast hb
    rw [div_add_div _ _ ha'.ne' hb'.ne', div_le_one (mul_pos ha' hb')] at this
    have h' : s 0 * b + a * s 1 ≤ a * b := by exact_mod_cast this
    rw [hw0, hw1, mul_comm b]
    exact h'
  have hsum : (wsub w g).natDegree + (wsub w h).natDegree ≤ a * b := by
    rw [← natDegree_mul (wsub_ne_zero w g hg0) (wsub_ne_zero w h hh0), ← map_mul, ← e]
    exact hwf
  have key : ∀ (k : Fin 2) (m : ℕ), f.coeff (Finsupp.single k m) ≠ 0 → w k * m = a * b →
      ∃ i j : ℕ, i + j = m ∧ w k * i = (wsub w g).natDegree ∧
        w k * j = (wsub w h).natDegree := by
    intro k m hm hwm
    have hmul : axis k f = axis k g * axis k h := by rw [e, map_mul]
    have hne : axis k f ≠ 0 := fun h0 => by
      apply hm
      rw [← axis_coeff, h0, coeff_zero]
    have hg' : axis k g ≠ 0 := fun h0 => hne (by rw [hmul, h0, zero_mul])
    have hh' : axis k h ≠ 0 := fun h0 => hne (by rw [hmul, h0, mul_zero])
    have hdeg : m ≤ (axis k g).natDegree + (axis k h).natDegree := by
      rw [← natDegree_mul hg' hh', ← hmul]
      apply le_natDegree_of_ne_zero
      rw [axis_coeff]
      exact hm
    have hax : ∀ q : MvPolynomial (Fin 2) K, axis k q ≠ 0 →
        w k * (axis k q).natDegree ≤ (wsub w q).natDegree := by
      intro q hq
      have h1 : q.coeff (Finsupp.single k (axis k q).natDegree) ≠ 0 := by
        rw [← axis_coeff]
        exact leadingCoeff_ne_zero.2 hq
      have h2 := le_wsub_natDegree w q _ h1
      refine le_trans (le_of_eq ?_) h2
      fin_cases k <;> simp
    have h1 := hax g hg'
    have h2 := hax h hh'
    have h3 : w k * m ≤ w k * (axis k g).natDegree + w k * (axis k h).natDegree := by
      rw [← mul_add]
      exact Nat.mul_le_mul_left _ hdeg
    have hwk : 0 < w k := by
      fin_cases k
      · exact hb
      · exact ha
    have h4 : (axis k g).natDegree + (axis k h).natDegree = m := by
      refine le_antisymm (Nat.le_of_mul_le_mul_left ?_ hwk) hdeg
      rw [mul_add]
      omega
    exact ⟨_, _, h4, by omega, by omega⟩
  obtain ⟨i, j, hij, hi, hj⟩ := key 0 a hfa (by rw [hw0, mul_comm])
  obtain ⟨i', j', _, hi', hj'⟩ := key 1 b hfb (by rw [hw1])
  rw [hw0] at hi hj
  rw [hw1] at hi' hj'
  have hdiv : a ∣ i := by
    have : a ∣ b * i := ⟨i', by omega⟩
    exact hab.dvd_of_dvd_mul_left this
  have hzero : ∀ q : MvPolynomial (Fin 2) K, (wsub w q).natDegree = 0 → q.totalDegree = 0 := by
    intro q hq
    rw [MvPolynomial.totalDegree_eq_zero_iff]
    intro s hs k
    have h1 := le_wsub_natDegree w q s (MvPolynomial.mem_support_iff.1 hs)
    rw [hq, hw0, hw1] at h1
    have h2 : b * s 0 = 0 := by omega
    have h3 : a * s 1 = 0 := by omega
    fin_cases k
    · exact (Nat.mul_eq_zero.1 h2).resolve_left (by omega)
    · exact (Nat.mul_eq_zero.1 h3).resolve_left (by omega)
  rcases Nat.eq_zero_or_pos i with h0 | hpos
  · have : (wsub w g).natDegree = 0 := by rw [← hi, h0, mul_zero]
    have := hzero g this
    omega
  · have hia : a ≤ i := Nat.le_of_dvd hpos hdiv
    have hj0 : j = 0 := by omega
    have : (wsub w h).natDegree = 0 := by rw [← hj, hj0, mul_zero]
    have := hzero h this
    omega

/-! ## The circle -/

lemma circle_uni :
    Irreducible (X ^ 2 + C (X ^ 2 - 1) : (ℂ[X])[X]) := by
  have hm : (X ^ 2 + C (X ^ 2 - 1) : (ℂ[X])[X]).Monic := monic_X_pow_add_C _ two_ne_zero
  have hd : (X ^ 2 + C (X ^ 2 - 1) : (ℂ[X])[X]).natDegree = 2 := natDegree_X_pow_add_C
  rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
  refine Multiset.eq_zero_of_forall_notMem fun q hq => ?_
  rw [mem_roots hm.ne_zero, IsRoot.def, eval_add, eval_pow, eval_X, eval_C] at hq
  have hsq : q ^ 2 = 1 - X ^ 2 := by linear_combination hq
  have hdeg : q.natDegree = 1 := by
    have h1 := congrArg natDegree hsq
    have h2 : (1 - X ^ 2 : ℂ[X]).natDegree = 2 := by
      rw [← C_1, natDegree_sub_eq_right_of_natDegree_lt, natDegree_X_pow]
      rw [natDegree_C, natDegree_X_pow]; omega
    rw [natDegree_pow, h2] at h1
    omega
  obtain ⟨c, d, rfl⟩ : ∃ c d : ℂ, q = C c * X + C d :=
    ⟨_, _, eq_X_add_C_of_natDegree_le_one hdeg.le⟩
  have e : (C c * X + C d) ^ 2 = C (c ^ 2) * X ^ 2 + C (2 * c * d) * X + C (d ^ 2) := by
    simp only [C_mul, C_pow, map_ofNat]
    ring
  rw [e] at hsq
  have h0 := congrArg (fun r : ℂ[X] => r.coeff 0) hsq
  have h1 := congrArg (fun r : ℂ[X] => r.coeff 1) hsq
  have h2 := congrArg (fun r : ℂ[X] => r.coeff 2) hsq
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X, coeff_one]
    at h0 h1 h2
  norm_num at h0 h1 h2
  rcases h1 with h1 | h1
  · rw [h1] at h2
    norm_num at h2
  · rw [h1] at h0
    norm_num at h0

/-- circle-holds -/
theorem circle_holds :
    Irreducible (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1 : MvPolynomial (Fin 2) ℂ) ∧
    (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + 1 : MvPolynomial (Fin 2) (ZMod 2))
      = (MvPolynomial.X 0 + MvPolynomial.X 1 + 1) ^ 2 := by
  constructor
  · set E : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] (ℂ[X])[X] :=
      (MvPolynomial.finSuccEquiv ℂ 1).trans
        (mapAlgEquiv (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1))) with hE
    have h0 : E (MvPolynomial.X 0) = X := by
      simp [hE, MvPolynomial.finSuccEquiv_X_zero]
    have h1 : E (MvPolynomial.X 1) = C X := by
      have : (1 : Fin 2) = Fin.succ 0 := rfl
      rw [this]
      have hu : MvPolynomial.uniqueAlgEquiv ℂ (Fin 1) (MvPolynomial.X 0) = X := by
        rw [MvPolynomial.uniqueAlgEquiv_apply, MvPolynomial.eval₂_X]
      rw [hE, AlgEquiv.trans_apply, MvPolynomial.finSuccEquiv_X_succ]
      show (C (MvPolynomial.X 0)).map (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1) :
        MvPolynomial (Fin 1) ℂ →+* ℂ[X]) = C X
      rw [Polynomial.map_C]
      exact congrArg C hu
    have himg : E (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1) = X ^ 2 + C (X ^ 2 - 1) := by
      rw [map_sub, map_add, map_pow, map_pow, map_one, h0, h1, C_sub, C_pow, C_1]
      ring
    apply (MulEquiv.irreducible_iff E).1
    rw [himg]
    exact circle_uni
  · have h2 : (2 : MvPolynomial (Fin 2) (ZMod 2)) = 0 := CharTwo.two_eq_zero
    linear_combination
      (-(MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 + MvPolynomial.X 1 :
        MvPolynomial (Fin 2) (ZMod 2))) * h2

end Arche.Lessons.Claims.PO2
