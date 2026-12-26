import Arche.Lessons.Next.N3Equation.PrimeShows
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.GroupTheory.SpecificGroups.Alternating

/-! The groups of `x⁴ + 1` and `x⁴ + 8x + 12` over `ℚ`, as in fld.inverse-galois.eg-quartics: the
group with four elements that is not cyclic, and a group with twelve elements. -/

noncomputable section
namespace Arche.Lessons.Next.N3Equation.SharedD

open Polynomial Places

/-! ### Irreducibility -/

/-- `x⁴ + qx + r` over the integers. -/
def quartic (q r : ℤ) : ℤ[X] := X ^ 4 + C q * X + C r

lemma quartic_natDegree (q r : ℤ) : (quartic q r).natDegree = 4 := by
  unfold quartic; compute_degree!

lemma quartic_monic (q r : ℤ) : (quartic q r).Monic := by
  unfold quartic; monicity!

/-- No linear and no quadratic factor over the integers. -/
lemma quartic_irreducible {q r : ℤ} (h1 : ∀ m : ℤ, m ^ 4 + q * m + r ≠ 0)
    (h2 : ∀ a b d : ℤ, b + d = a ^ 2 → a * (d - b) = q → b * d ≠ r) :
    Irreducible ((quartic q r).map (Int.castRingHom ℚ)) := by
  have mon := quartic_monic q r
  refine (mon.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp ?_
  refine mon.irreducible_iff_natDegree'.mpr ⟨fun h => ?_, fun u v hu hv huv hd => ?_⟩
  · have := quartic_natDegree q r
    rw [h] at this; simp at this
  rw [quartic_natDegree, Finset.mem_Ioc] at hd
  have deg : u.natDegree + v.natDegree = 4 := by
    rw [← hu.natDegree_mul hv, huv, quartic_natDegree]
  obtain ⟨hd0, hd2⟩ := hd
  have hd2 : v.natDegree ≤ 2 := hd2
  obtain hv1 | hv2 : v.natDegree = 1 ∨ v.natDegree = 2 := by omega
  · have ev : v = X + C (v.coeff 0) := hv.eq_X_add_C hv1
    have := congrArg (eval (-v.coeff 0)) huv
    rw [eval_mul, ev] at this
    simp only [quartic, eval_add, eval_mul, eval_pow, eval_X, eval_C, coeff_add, coeff_X_zero,
      coeff_C_zero, zero_add, neg_add_cancel, mul_zero] at this
    exact h1 _ this.symm
  · have hu2 : u.natDegree = 2 := by omega
    have form : ∀ w : ℤ[X], w.Monic → w.natDegree = 2 → w = X ^ 2 + C (w.coeff 1) * X + C (w.coeff 0) := by
      intro w hw h
      conv_lhs => rw [w.as_sum_range_C_mul_X_pow, h]
      have : w.coeff 2 = 1 := by rw [← h]; exact hw
      simp [Finset.sum_range_succ, this]; ring
    set b := u.coeff 0 with hb
    set c := u.coeff 1 with hc
    set d := v.coeff 0 with hd
    set a := v.coeff 1 with ha
    have key : (X ^ 4 + C (a + c) * X ^ 3 + C (b + d + a * c) * X ^ 2 + C (c * d + a * b) * X
        + C (b * d) : ℤ[X]) = X ^ 4 + C q * X + C r := by
      rw [← quartic, ← huv, form u hu hu2, form v hv hv2]
      simp only [map_add, map_mul]; ring
    have c0 := congrArg (fun w : ℤ[X] => w.coeff 0) key
    have c1 := congrArg (fun w : ℤ[X] => w.coeff 1) key
    have c2 := congrArg (fun w : ℤ[X] => w.coeff 2) key
    have c3 := congrArg (fun w : ℤ[X] => w.coeff 3) key
    clear_value a b c d
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at c0 c1 c2 c3
    norm_num at c0 c1 c2 c3
    have hca : c = -a := by linarith
    rw [hca] at c1 c2
    exact h2 (-a) b d (by linarith) (by linarith) c0

lemma irreducible_one : Irreducible ((quartic 0 1).map (Int.castRingHom ℚ)) := by
  refine quartic_irreducible (fun m h => by
    have : 0 ≤ m ^ 4 := by positivity
    linarith) fun a b d h1 h2 h3 => ?_
  rcases mul_eq_zero.mp h2 with rfl | h
  · have : d = -b := by linarith
    subst this; nlinarith [sq_nonneg b]
  · have : d = b := by linarith
    subst this
    have hb : d = 1 ∨ d = -1 := by
      rcases Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ h3) with h | h <;> simp [h]
    rcases hb with rfl | rfl
    · have : a ≤ 1 := by nlinarith
      have : -1 ≤ a := by nlinarith
      interval_cases a <;> omega
    · nlinarith [sq_nonneg a]

lemma irreducible_twelve : Irreducible ((quartic 8 12).map (Int.castRingHom ℚ)) := by
  refine quartic_irreducible (fun m => ?_) fun a b d h1 h2 h3 => ?_
  · nlinarith [sq_nonneg (m ^ 2 - 2), sq_nonneg (m + 1), sq_nonneg (m + 2), sq_nonneg (m ^ 2 - 1)]
  · have hbd : 0 < b := by nlinarith [sq_nonneg a, sq_nonneg (b - d)]
    have hd : 0 < d := by nlinarith
    have hb : b ≤ 12 := by nlinarith
    have ha : a ≤ 4 := by nlinarith
    have ha' : -4 ≤ a := by nlinarith
    interval_cases a <;> interval_cases b <;> omega

/-! ### The setting for four roots -/

variable {L : Type*} [Field L] [Algebra ℚ L]

/-- `σ ↦` its permutation of the roots, as a homomorphism. -/
def permHom {ι : Type*} [Fintype ι] {f : ℤ[X]} {α : ι → L} (h : IsRootList f α) :
    (L ≃ₐ[ℚ] L) →* Equiv.Perm ι where
  toFun := h.perm
  map_one' := Equiv.ext fun i => h.injective (by rw [← h.perm_spec]; rfl)
  map_mul' σ τ := Equiv.ext fun i => h.injective (by
    rw [← h.perm_spec, Equiv.Perm.mul_apply, ← h.perm_spec, ← h.perm_spec]; rfl)

lemma permHom_injective {ι : Type*} [Fintype ι] {f : ℤ[X]} {α : ι → L} (h : IsRootList f α) :
    Function.Injective (permHom h) := fun σ τ e => h.ext fun i => by
  rw [h.perm_spec, h.perm_spec]
  exact congrArg α (DFunLike.congr_fun e i)

/-- The degree of an irreducible polynomial over `ℚ` with a root in `L` divides `|G|`. -/
lemma degree_dvd_card {ι : Type*} [Fintype ι] {f : ℤ[X]} {α : ι → L} (h : IsRootList f α)
    {g : ℚ[X]} (irr : Irreducible g) {x : L} (hx : aeval x g = 0) :
    g.natDegree ∣ Nat.card (L ≃ₐ[ℚ] L) := by
  obtain ⟨_, _⟩ := h.isGalois
  have int : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  rw [IsGalois.card_aut_eq_finrank,
    natDegree_eq_of_degree_eq (degree_eq_degree_of_associated
      ((minpoly.irreducible int).associated_of_dvd irr (minpoly.dvd _ x hx)).symm)]
  exact minpoly.degree_dvd int

lemma root_eq {q r : ℤ} {ι : Type*} [Fintype ι] {α : ι → L} (h : IsRootList (quartic q r) α)
    (i : ι) : α i ^ 4 + q * α i + r = 0 := by
  have := (h.eval_eq_zero_iff (α i)).mpr ⟨i, rfl⟩
  simpa [quartic] using this

lemma aeval_root {q r : ℤ} {ι : Type*} [Fintype ι] {α : ι → L} (h : IsRootList (quartic q r) α)
    (i : ι) : aeval (α i) ((quartic q r).map (Int.castRingHom ℚ)) = 0 := by
  have := root_eq h i
  simpa [quartic] using this

lemma natDegree_rat (q r : ℤ) : ((quartic q r).map (Int.castRingHom ℚ)).natDegree = 4 := by
  rw [(quartic_monic q r).natDegree_map, quartic_natDegree]

/-! ### `x⁴ + 1` -/

omit [Algebra ℚ L] in
lemma four_roots {a b : L} (ha : a ^ 4 = -1) (hb : b ^ 4 = -1) :
    b = a ∨ b = -a ∨ b = a ^ 3 ∨ b = -a ^ 3 := by
  have : (b - a) * ((b + a) * ((b - a ^ 3) * (b + a ^ 3))) = 0 := by
    linear_combination hb + (a ^ 4 - 1 - b ^ 2 * a ^ 2) * ha
  rcases mul_eq_zero.mp this with h | h
  · exact .inl (sub_eq_zero.mp h)
  rcases mul_eq_zero.mp h with h | h
  · exact .inr (.inl (eq_neg_of_add_eq_zero_left h))
  rcases mul_eq_zero.mp h with h | h
  · exact .inr (.inr (.inl (sub_eq_zero.mp h)))
  · exact .inr (.inr (.inr (eq_neg_of_add_eq_zero_left h)))

/-- The group of `x⁴ + 1` has four elements and is not cyclic. -/
lemma group_one {ι : Type*} [Fintype ι] {α : ι → L} (h : IsRootList (quartic 0 1) α) (i₀ : ι) :
    Nat.card (L ≃ₐ[ℚ] L) = 4 ∧ ¬ IsCyclic (L ≃ₐ[ℚ] L) := by
  obtain ⟨_, _⟩ := h.isGalois
  have pow4 : ∀ i, α i ^ 4 = -1 := fun i => by
    have := root_eq h i
    push_cast at this
    linear_combination this
  have int : IsIntegral ℚ (α i₀) := Algebra.IsIntegral.isIntegral _
  have top : IntermediateField.adjoin ℚ {α i₀} = ⊤ := by
    rw [eq_top_iff, ← h.gen, IntermediateField.adjoin_le_iff]
    rintro - ⟨i, rfl⟩
    have m := IntermediateField.mem_adjoin_simple_self ℚ (α i₀)
    rcases four_roots (pow4 i₀) (pow4 i) with e | e | e | e <;> rw [SetLike.mem_coe, e]
    · exact m
    · exact neg_mem m
    · exact pow_mem m 3
    · exact neg_mem (pow_mem m 3)
  have card : Nat.card (L ≃ₐ[ℚ] L) = 4 := by
    rw [IsGalois.card_aut_eq_finrank, ← IntermediateField.finrank_top', ← top,
      IntermediateField.adjoin.finrank int, ← natDegree_rat 0 1]
    exact natDegree_eq_of_degree_eq (degree_eq_degree_of_associated
      ((minpoly.irreducible int).associated_of_dvd irreducible_one
        (minpoly.dvd _ _ (aeval_root h i₀))))
  refine ⟨card, fun cyc => ?_⟩
  obtain ⟨g, hg⟩ := cyc.exists_ofOrder_eq_natCard
  have sq : g ^ 2 = 1 := h.ext fun i => by
    change g (g (α i)) = α i
    have h1 := pow4 i
    have h2 : g (α i) ^ 4 = -1 := by rw [← map_pow, h1, map_neg, map_one]
    rcases four_roots h1 h2 with e | e | e | e
    · rw [e, e]
    · rw [e, map_neg, e, neg_neg]
    · rw [e, map_pow, e]; linear_combination (α i ^ 5 - α i) * h1
    · rw [e, map_neg, map_pow, e]; linear_combination (α i ^ 5 - α i) * h1
  have := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one sq)
  omega

/-! ### `x⁴ + 8x + 12` -/

lemma resolvent_irreducible : Irreducible (X ^ 3 - C 48 * X - C 64 : ℚ[X]) := by
  have deg : (X ^ 3 - C 48 * X - C 64 : ℚ[X]).natDegree = 3 := by compute_degree!
  refine (irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)).mpr ?_
  refine Multiset.eq_zero_of_forall_notMem fun x hx => ?_
  have hx := (mem_roots'.mp hx).2
  let F : ℤ[X] := X ^ 3 - C 48 * X - C 64
  have mon : F.Monic := by simp only [F]; monicity!
  obtain ⟨m, rfl, -⟩ := exists_integer_of_is_root_of_monic mon (r := x) (by
    simp only [F, map_sub, map_mul, map_pow, aeval_X, aeval_C]
    simpa [IsRoot.def] using hx)
  have e : m ^ 3 - 48 * m - 64 = 0 := by
    have : ((m : ℚ) ^ 3 - 48 * m - 64) = 0 := by simpa [IsRoot.def] using hx
    exact_mod_cast this
  have e5 : ((m : ZMod 5)) ^ 3 - 48 * m - 64 = 0 := by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 5) e
  have no : ∀ t : ZMod 5, t ^ 3 - 48 * t - 64 ≠ 0 := by decide
  exact no _ e5

/-- The coefficients of `x⁴ + 8x + 12` as symmetric values of the roots. -/
lemma vieta {α : Fin 4 → L} (h : IsRootList (quartic 8 12) α) :
    α 0 + α 1 + α 2 + α 3 = 0 ∧
    α 0 * α 1 + α 0 * α 2 + α 0 * α 3 + α 1 * α 2 + α 1 * α 3 + α 2 * α 3 = 0 ∧
    α 0 * α 1 * α 2 + α 0 * α 1 * α 3 + α 0 * α 2 * α 3 + α 1 * α 2 * α 3 = -8 ∧
    α 0 * α 1 * α 2 * α 3 = 12 := by
  have e := h.prod
  have l : (quartic 8 12).map (Int.castRingHom L) = X ^ 4 + C 8 * X + C 12 := by
    rw [show C (8 : L) = C (Int.castRingHom L 8) by simp,
      show C (12 : L) = C (Int.castRingHom L 12) by simp]
    simp only [quartic, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C]
  have r : ∏ i, (X - C (α i)) = X ^ 4 - C (α 0 + α 1 + α 2 + α 3) * X ^ 3
      + C (α 0 * α 1 + α 0 * α 2 + α 0 * α 3 + α 1 * α 2 + α 1 * α 3 + α 2 * α 3) * X ^ 2
      - C (α 0 * α 1 * α 2 + α 0 * α 1 * α 3 + α 0 * α 2 * α 3 + α 1 * α 2 * α 3) * X
      + C (α 0 * α 1 * α 2 * α 3) := by
    simp only [Fin.prod_univ_four, map_add, map_mul]; ring
  rw [l, r] at e
  generalize α 0 + α 1 + α 2 + α 3 = e1 at e ⊢
  generalize α 0 * α 1 + α 0 * α 2 + α 0 * α 3 + α 1 * α 2 + α 1 * α 3 + α 2 * α 3 = e2 at e ⊢
  generalize α 0 * α 1 * α 2 + α 0 * α 1 * α 3 + α 0 * α 2 * α 3 + α 1 * α 2 * α 3 = e3 at e ⊢
  generalize α 0 * α 1 * α 2 * α 3 = e4 at e ⊢
  have c0 := congrArg (fun w : L[X] => w.coeff 0) e
  have c1 := congrArg (fun w : L[X] => w.coeff 1) e
  have c2 := congrArg (fun w : L[X] => w.coeff 2) e
  have c3 := congrArg (fun w : L[X] => w.coeff 3) e
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at c0 c1 c2 c3
  norm_num at c0 c1 c2 c3
  exact ⟨c3, c2.symm, by linear_combination c1, c0.symm⟩

/-- The discriminant of `x⁴ + 8x + 12` is `576²`, a square, so all permutations are even. -/
lemma even {α : Fin 4 → L} (h : IsRootList (quartic 8 12) α) (σ : L ≃ₐ[ℚ] L) :
    Equiv.Perm.sign (h.perm σ) = 1 := by
  have := charZero L
  obtain ⟨h1, h2, h3, h4⟩ := vieta h
  let δ := (Matrix.vandermonde α).det
  have form : δ = (α 1 - α 0) * (α 2 - α 0) * (α 3 - α 0) * (α 2 - α 1) * (α 3 - α 1)
      * (α 3 - α 2) := by
    simp only [δ, Matrix.det_vandermonde, Fin.prod_univ_four]
    rw [show Finset.Ioi (0 : Fin 4) = {1, 2, 3} by decide,
      show Finset.Ioi (1 : Fin 4) = {2, 3} by decide, show Finset.Ioi (2 : Fin 4) = {3} by decide,
      show Finset.Ioi (3 : Fin 4) = ∅ by decide]
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide)]
    simp only [Finset.prod_singleton, Finset.prod_empty]
    ring
  have hs : δ ^ 2 = 576 ^ 2 := by
    have e3 : α 3 = -(α 0 + α 1 + α 2) := by linear_combination h1
    rw [form]
    rw [e3] at h2 h3 h4 ⊢
    generalize α 0 = a at *
    generalize α 1 = b at *
    generalize α 2 = c at *
    have disc : ((b - a) * (c - a) * (-(a + b + c) - a) * (c - b) * (-(a + b + c) - b)
        * (-(a + b + c) - c)) ^ 2 =
        (fun p q r : L => 16 * p ^ 4 * r - 4 * p ^ 3 * q ^ 2 - 128 * p ^ 2 * r ^ 2
          + 144 * p * q ^ 2 * r - 27 * q ^ 4 + 256 * r ^ 3)
        (a * b + a * c + a * -(a + b + c) + b * c + b * -(a + b + c) + c * -(a + b + c))
        (a * b * c + a * b * -(a + b + c) + a * c * -(a + b + c) + b * c * -(a + b + c))
        (a * b * c * -(a + b + c)) := by ring
    rw [disc, h2, h3, h4]; norm_num
  have hδ : σ δ = δ := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with e | e
    · rw [e]; exact map_ofNat σ 576
    · rw [e, map_neg]; exact congrArg _ (map_ofNat σ 576)
  have ne : δ ≠ 0 := fun e => by rw [e] at hs; norm_num at hs
  have hσ : σ δ = (Equiv.Perm.sign (h.perm σ) : ℤ) * δ := by
    have := Matrix.det_permute (h.perm σ) (Matrix.vandermonde α)
    rw [← this]
    change (σ : L →+* L) _ = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.vandermonde_apply,
      Matrix.submatrix_apply, map_pow, id]
    congr 1
    exact h.perm_spec σ i
  rw [hδ] at hσ
  rcases Int.units_eq_one_or (Equiv.Perm.sign (h.perm σ)) with e | e
  · exact e
  · rw [e] at hσ
    exfalso
    apply ne
    have : (2 : L) * δ = 0 := by push_cast at hσ; linear_combination hσ
    simpa using this

/-- The group of `x⁴ + 8x + 12` has twelve elements. -/
lemma group_twelve {α : Fin 4 → L} (h : IsRootList (quartic 8 12) α) :
    Nat.card (L ≃ₐ[ℚ] L) = 12 := by
  obtain ⟨_, _⟩ := h.isGalois
  have four : 4 ∣ Nat.card (L ≃ₐ[ℚ] L) := by
    have := degree_dvd_card h irreducible_twelve (aeval_root h 0)
    rwa [natDegree_rat] at this
  have three : 3 ∣ Nat.card (L ≃ₐ[ℚ] L) := by
    obtain ⟨h1, h2, h3, h4⟩ := vieta h
    have res : (α 0 * α 1 + α 2 * α 3) ^ 3
        - (α 0 * α 1 + α 0 * α 2 + α 0 * α 3 + α 1 * α 2 + α 1 * α 3 + α 2 * α 3)
          * (α 0 * α 1 + α 2 * α 3) ^ 2
        + ((α 0 + α 1 + α 2 + α 3)
            * (α 0 * α 1 * α 2 + α 0 * α 1 * α 3 + α 0 * α 2 * α 3 + α 1 * α 2 * α 3)
          - 4 * (α 0 * α 1 * α 2 * α 3)) * (α 0 * α 1 + α 2 * α 3)
        - ((α 0 * α 1 * α 2 + α 0 * α 1 * α 3 + α 0 * α 2 * α 3 + α 1 * α 2 * α 3) ^ 2
          + (α 0 + α 1 + α 2 + α 3) ^ 2 * (α 0 * α 1 * α 2 * α 3)
          - 4 * (α 0 * α 1 + α 0 * α 2 + α 0 * α 3 + α 1 * α 2 + α 1 * α 3 + α 2 * α 3)
            * (α 0 * α 1 * α 2 * α 3)) = 0 := by ring
    rw [h1, h2, h3, h4] at res
    have := degree_dvd_card h resolvent_irreducible (x := α 0 * α 1 + α 2 * α 3) (by
      simp only [map_sub, map_mul, map_pow, aeval_X, map_ofNat]
      linear_combination res)
    rwa [show (X ^ 3 - C 48 * X - C 64 : ℚ[X]).natDegree = 3 by compute_degree!] at this
  have dvd : 12 ∣ Nat.card (L ≃ₐ[ℚ] L) :=
    (by norm_num : Nat.Coprime 4 3).mul_dvd_of_dvd_of_dvd four three
  have le : Nat.card (L ≃ₐ[ℚ] L) ≤ 12 := by
    let F : (L ≃ₐ[ℚ] L) → alternatingGroup (Fin 4) := fun σ => ⟨h.perm σ, even h σ⟩
    have inj : Function.Injective F := fun σ τ e => permHom_injective h (congrArg Subtype.val e)
    have := Nat.card_le_card_of_injective F inj
    rw [nat_card_alternatingGroup, Nat.card_fin] at this
    exact this
  exact le_antisymm le (Nat.le_of_dvd Nat.card_pos dvd)

end Arche.Lessons.Next.N3Equation.SharedD
