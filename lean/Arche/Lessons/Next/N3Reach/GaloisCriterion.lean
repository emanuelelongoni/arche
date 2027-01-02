import Arche.Lessons.Straightedge
import Arche.Lessons.Galois.Correspondence
import Mathlib.FieldTheory.Relrank
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.GroupTheory.Sylow
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# All roots together decide

Certifies `fld.reach.galois-criterion.proof`. "Constructible" is `Arche.Straightedge.Xmark`: the point
`(z, 0)` can be marked with ruler and compass (`fld.draw.rules`).

For other files: `constructible_of_galois` is the direction from (b) to (a), and `twoPower_sqrt` says
that a square root keeps the degree a power of 2.
-/

namespace Arche.Lessons.Next.N3Reach.GaloisCriterion

open Polynomial IntermediateField Module Arche.Straightedge

noncomputable section

/-- The degree of `P` over `ℚ` is a power of 2. -/
def TwoPower (P : IntermediateField ℚ ℂ) : Prop := ∃ n : ℕ, finrank ℚ P = 2 ^ n

theorem TwoPower.finite {P : IntermediateField ℚ ℂ} (h : TwoPower P) : FiniteDimensional ℚ P := by
  obtain ⟨n, hn⟩ := h
  exact FiniteDimensional.of_finrank_pos (by rw [hn]; positivity)

theorem TwoPower.of_le {P Q : IntermediateField ℚ ℂ} (h : TwoPower Q) (le : P ≤ Q) : TwoPower P := by
  obtain ⟨n, hn⟩ := h
  have hd : finrank ℚ P ∣ 2 ^ n := hn ▸ ⟨_, (finrank_bot_mul_relfinrank le).symm⟩
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  exact ⟨m, hm⟩

/-- The real numbers inside the complex numbers. -/
def toC : ℝ →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ ℝ ℂ

@[simp] theorem toC_apply (x : ℝ) : toC x = (x : ℂ) := rfl

/-! ### Step 1 -/

/-- A square root of an element of `F` multiplies the degree by 1 or 2. -/
theorem twoPower_sqrt {F : IntermediateField ℚ ℂ} (hF : TwoPower F) {w : ℂ} (hw : w ^ 2 ∈ F) :
    TwoPower (F ⊔ ℚ⟮w⟯) := by
  obtain ⟨n, hn⟩ := hF
  let p : F[X] := X ^ 2 - C ⟨w ^ 2, hw⟩
  have mon : p.Monic := monic_X_pow_sub_C _ two_ne_zero
  have root : aeval w p = 0 := by
    simp only [p, map_sub, map_pow, aeval_X, aeval_C]
    exact sub_self _
  have hi : IsIntegral F w := ⟨p, mon, root⟩
  have upper := natDegree_le_of_dvd (minpoly.dvd F w root) mon.ne_zero
  rw [show p.natDegree = 2 from natDegree_X_pow_sub_C _, ← adjoin.finrank hi] at upper
  have lower : 0 < finrank F F⟮w⟯ := by
    rw [adjoin.finrank hi]; exact minpoly.natDegree_pos hi
  have e : finrank ℚ (F ⊔ ℚ⟮w⟯ : IntermediateField ℚ ℂ) = 2 ^ n * finrank F F⟮w⟯ := by
    rw [← restrictScalars_adjoin_eq_sup, ← hn]
    exact (finrank_mul_finrank ℚ F F⟮w⟯).symm
  rcases (show finrank F F⟮w⟯ = 1 ∨ finrank F F⟮w⟯ = 2 by omega) with h | h
  · exact ⟨n, by rw [e, h, mul_one]⟩
  · exact ⟨n + 1, by rw [e, h, pow_succ]⟩

/-- One square root after the other. -/
theorem twoPower_sqrts {F : IntermediateField ℚ ℂ} (hF : TwoPower F) (S : Finset ℂ)
    (hS : ∀ w ∈ S, w ^ 2 ∈ F) : TwoPower (F ⊔ adjoin ℚ (S : Set ℂ)) := by
  induction S using Finset.induction_on with
  | empty => simpa using hF
  | insert w S _ ih =>
    have h := ih fun v hv => hS v (Finset.mem_insert_of_mem hv)
    have h' := twoPower_sqrt h (w := w)
      ((le_sup_left : F ≤ _) (hS w (Finset.mem_insert_self w S)))
    rwa [sup_assoc, ← adjoin_union, Set.union_singleton, ← Finset.coe_insert] at h'

/-- The construction of `P_{i+1}`: let `h = ∏ (X² - σ(a))`. Its coefficients are rational, and `P` with
the roots of `h` is Galois over `ℚ`, of degree a power of 2, and contains the square roots of `a`. -/
theorem symmetric_step (P : IntermediateField ℚ ℂ) [IsGalois ℚ P] (hP : TwoPower P) (a : P) :
    ∃ P' : IntermediateField ℚ ℂ, P ≤ P' ∧ IsGalois ℚ P' ∧ TwoPower P' ∧
      ∀ w : ℂ, w ^ 2 = a → w ∈ P' := by
  classical
  have := hP.finite
  let h : P[X] := ∏ σ : P ≃ₐ[ℚ] P, (X ^ 2 - C (σ a))
  have hm : h.Monic := monic_prod_of_monic _ _ fun σ _ => monic_X_pow_sub_C _ two_ne_zero
  -- the group permutes the factors, so `h` has rational coefficients
  have hfix (τ : P ≃ₐ[ℚ] P) : h.map (τ : P →+* P) = h := by
    simp only [h, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
    exact Fintype.prod_equiv (Equiv.mulLeft τ) _ _ fun σ => rfl
  obtain ⟨h₁, hh⟩ : ∃ h₁ : ℚ[X], h₁.map (algebraMap ℚ P) = h := by
    refine (mem_lifts _).mp ((lifts_iff_coeff_lifts _).mpr fun n => ?_)
    refine (IsGalois.mem_bot_iff_fixed (F := ℚ) (h.coeff n)).mpr fun τ => ?_
    conv_rhs => rw [← hfix τ, coeff_map]
    rfl
  have h1 : h₁ ≠ 0 := by rintro rfl; exact hm.ne_zero (by rw [← hh, Polynomial.map_zero])
  have roots (w : ℂ) : w ∈ h₁.rootSet ℂ ↔ ∃ σ : P ≃ₐ[ℚ] P, w ^ 2 = σ a := by
    rw [mem_rootSet, and_iff_right h1, ← aeval_map_algebraMap P, hh]
    simp only [h, map_prod, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, map_sub, map_pow,
      aeval_X, aeval_C, sub_eq_zero]
    rfl
  -- `P` is the splitting field of `h₀`
  obtain ⟨h₀, sep, sp⟩ := IsGalois.is_separable_splitting_field ℚ P
  have h0 : h₀ ≠ 0 := sep.ne_zero
  have hP₀ : P = adjoin ℚ (h₀.rootSet ℂ) :=
    (isSplittingField_iff.mp sp).2
  have hP' : P ⊔ adjoin ℚ (h₁.rootSet ℂ) = adjoin ℚ ((h₀ * h₁).rootSet ℂ) := by
    conv_lhs => rw [hP₀]
    rw [← adjoin_union]
    congr 1
    ext w
    simp only [Set.mem_union, mem_rootSet, map_mul, mul_eq_zero, ne_eq, h0, h1, mul_ne_zero h0 h1,
      not_false_eq_true, true_and]
  refine ⟨P ⊔ adjoin ℚ (h₁.rootSet ℂ), le_sup_left, ?_, ?_, fun w hw => ?_⟩
  · -- so the new field is the splitting field of `h₀ h₁`
    rw [hP']
    have := adjoin_rootSet_isSplittingField (IsAlgClosed.splits ((h₀ * h₁).map (algebraMap ℚ ℂ)))
    have : Normal ℚ (adjoin ℚ ((h₀ * h₁).rootSet ℂ)) := Normal.of_isSplittingField (h₀ * h₁)
    exact { }
  · have := twoPower_sqrts hP (h₁.rootSet ℂ).toFinset fun w hw => by
      obtain ⟨σ, hσ⟩ := (roots w).mp (Set.mem_toFinset.mp hw)
      rw [hσ]
      exact (σ a).2
    rwa [Set.coe_toFinset] at this
  · exact (le_sup_right : _ ≤ P ⊔ _) (subset_adjoin ℚ _ ((roots w).mpr ⟨1, hw⟩))

/-- Completing the square: a step of degree 2 adjoins one square root. -/
theorem one_sqrt (F : FieldR) (E : IntermediateField F ℝ) (h2 : finrank F E = 2) :
    ∃ w : ℝ, w ^ 2 ∈ F ∧ F⟮w⟯ = E := by
  obtain ⟨x, hxE, hx⟩ : ∃ x ∈ E, x ∉ F := by
    by_contra! h
    have : E = ⊥ := eq_bot_iff.mpr fun x hx => mem_bot.mpr ⟨⟨x, h x hx⟩, rfl⟩
    rw [this, IntermediateField.finrank_bot] at h2
    omega
  obtain ⟨b, c, e⟩ := quadraticTerms F E h2 ⟨x, hxE⟩ hx
  have e : x ^ 2 + b.1 * x + c.1 = 0 := e
  have two : (2 : ℝ) ∈ F := by norm_num
  have hs : (2 * x + b) ^ 2 ∈ F := by
    rw [show (2 * x + b.1) ^ 2 = b.1 ^ 2 - 2 * 2 * c.1 by linear_combination 4 * e]
    exact F.sub_mem (F.pow_mem b.2 2) (F.mul_mem (F.mul_mem two two) c.2)
  have hw : 2 * x + b.1 ∉ F := fun h => hx (by
    have := F.div_mem (F.sub_mem h b.2) two
    rwa [add_sub_cancel_right, mul_div_cancel_left₀ x two_ne_zero] at this)
  have := FiniteDimensional.of_finrank_pos (show 0 < finrank F E by omega)
  refine ⟨2 * x + b, hs, eq_of_le_of_finrank_eq ?_ (by rw [quadratic hs hw, h2])⟩
  refine adjoin_simple_le_iff.mpr (E.add_mem (E.mul_mem ?_ hxE) (E.algebraMap_mem b))
  exact E.algebraMap_mem ⟨2, two⟩

/-- Step 1. The last field of a real quadratic tower lies in a field that is Galois over `ℚ` and has a
power of 2 as its degree. -/
theorem climb {F : FieldR} (t : Tower F) :
    ∃ P : IntermediateField ℚ ℂ, F ≤ P.comap toC ∧ IsGalois ℚ P ∧ TwoPower P := by
  induction t with
  | start => exact ⟨⊥, bot_le, inferInstance, 0, IntermediateField.finrank_bot⟩
  | @step F E _ h2 ih =>
    obtain ⟨P, le, gal, tp⟩ := ih
    obtain ⟨w, hw, rfl⟩ := one_sqrt F E h2
    obtain ⟨P', le', gal', tp', hP'⟩ := symmetric_step P tp ⟨((w ^ 2 : ℝ) : ℂ), le hw⟩
    have hF : F ≤ P'.comap toC := fun x hx => le' (le hx)
    have hwP : w ∈ P'.comap toC := hP' (w : ℂ) (by push_cast; rfl)
    have hE : F⟮w⟯ ≤ extendScalars hF := adjoin_simple_le_iff.mpr hwP
    exact ⟨P', fun x hx => hE hx, gal', tp'⟩

/-! ### Step 2 -/

/-- The field `N` that all complex roots of the minimal polynomial of `z` generate. -/
def rootField (z : ℝ) : IntermediateField ℚ ℂ := adjoin ℚ ((minpoly ℚ z).rootSet ℂ)

/-- A Galois extension of `ℚ` that contains `z` contains all roots of the minimal polynomial. -/
theorem rootField_le (z : ℝ) (P : IntermediateField ℚ ℂ) [IsGalois ℚ P] (hz : (z : ℂ) ∈ P) :
    rootField z ≤ P := by
  have hs := IsGalois.splits ℚ (⟨z, hz⟩ : P)
  have e : minpoly ℚ (⟨z, hz⟩ : P) = minpoly ℚ z := by
    rw [← minpoly.algHom_eq P.val P.val.injective, ← minpoly.algHom_eq toC toC.injective]
    rfl
  rw [e] at hs
  refine adjoin_le_iff.mpr fun x hx => ?_
  rw [← hs.image_rootSet P.val] at hx
  obtain ⟨y, -, rfl⟩ := hx
  exact y.2

/-- Step 2. From (a) follows (b). -/
theorem degree_of_constructible (z : ℝ) (h : Xmark z) : TwoPower (rootField z) := by
  obtain ⟨F, t, hz⟩ := (criterion z).mp h
  obtain ⟨P, le, _, tp⟩ := climb t
  exact tp.of_le (rootField_le z P (le hz))

/-! ### Step 3 -/

/-- (c): there are fields `ℚ = M 0 ⊆ M 1 ⊆ ⋯ ⊆ M r = ℚ(z)` in which each step has degree 2. -/
def HasChain (z : ℝ) : Prop :=
  ∃ (r : ℕ) (M : ℕ → IntermediateField ℚ ℝ), M 0 = ⊥ ∧ M r = ℚ⟮z⟯ ∧
    ∀ i < r, ∃ le : M i ≤ M (i + 1), finrank (M i) (extendScalars le) = 2

/-- The chain of subgroups. If `H ≠ K`, then `H` lies in a subgroup of index 2 in `K`; go on with it. -/
theorem subgroup_chain {G : Type*} [Group G] [Finite G] (H : Subgroup G) (d : ℕ) :
    ∀ K : Subgroup G, H ≤ K → Nat.card K = Nat.card H * 2 ^ d → (∃ n, Nat.card K = 2 ^ n) →
      ∃ J : ℕ → Subgroup G, J 0 = K ∧ J d = H ∧
        ∀ i < d, H ≤ J (i + 1) ∧ J (i + 1) ≤ J i ∧ Nat.card (J i) = 2 * Nat.card (J (i + 1)) := by
  induction d with
  | zero =>
    intro K le hc _
    refine ⟨fun _ => K, rfl, ?_, fun i hi => absurd hi i.not_lt_zero⟩
    exact (Subgroup.eq_of_le_of_card_ge le (by rw [hc, pow_zero, mul_one])).symm
  | succ d ih =>
    rintro K le hc ⟨n, hn⟩
    obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (hn ▸ Dvd.intro _ hc.symm)
    obtain ⟨K₁, h1, hH, hK⟩ := Sylow.exists_subgroup_card_pow_prime_le_le Nat.prime_two
      (n := m + d) (H := H) (L := K) (by rw [hm, pow_add]; exact dvd_mul_right _ _)
      (by rw [hc, hm, ← pow_add]; exact pow_dvd_pow 2 (by omega)) le
    obtain ⟨J, j0, jd, hJ⟩ := ih K₁ hH (by rw [h1, hm, pow_add]) ⟨_, h1⟩
    refine ⟨fun i => i.casesOn K J, rfl, jd, fun i hi => ?_⟩
    cases i with
    | zero =>
      change H ≤ J 0 ∧ J 0 ≤ K ∧ Nat.card K = 2 * Nat.card (J 0)
      rw [j0, h1, hc, hm]
      exact ⟨hH, hK, by ring⟩
    | succ i => exact hJ i (by omega)

/-- Step 3 for any Galois extension `P` of `ℚ` that contains `z` and has a power of 2 as its degree. -/
theorem chain_of_galois (z : ℝ) (P : IntermediateField ℚ ℂ) [IsGalois ℚ P] (hP : TwoPower P)
    (hz : (z : ℂ) ∈ P) : HasChain z := by
  have := hP.finite
  obtain ⟨-, back, anti, -, deg⟩ := Galois.Correspondence.correspondence (K := ℚ) (L := P)
  let z' : P := ⟨z, hz⟩
  -- `H` is the subgroup that fixes `z`; it belongs to `ℚ(z)`
  let H : Subgroup (P ≃ₐ[ℚ] P) := ℚ⟮z'⟯.fixingSubgroup
  have hG : ∃ n, Nat.card (⊤ : Subgroup (P ≃ₐ[ℚ] P)) = 2 ^ n := by
    obtain ⟨n, hn⟩ := hP
    exact ⟨n, by rw [Subgroup.card_top, IsGalois.card_aut_eq_finrank, hn]⟩
  obtain ⟨d, hd⟩ : ∃ d, Nat.card (⊤ : Subgroup (P ≃ₐ[ℚ] P)) = Nat.card H * 2 ^ d := by
    obtain ⟨n, hn⟩ := hG
    obtain ⟨k, hk⟩ := Subgroup.card_dvd_of_le (le_top : H ≤ ⊤)
    obtain ⟨d, -, h⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (hn ▸ Dvd.intro_left _ hk.symm)
    exact ⟨d, h ▸ hk⟩
  obtain ⟨J, j0, jd, hJ⟩ := subgroup_chain H d ⊤ le_top hd hG
  have hHJ (i : ℕ) (hi : i ≤ d) : H ≤ J i := by
    cases i with
    | zero => rw [j0]; exact le_top
    | succ i => exact (hJ i hi).1
  -- the fields, seen inside the real numbers
  have hzr : (lift ℚ⟮z'⟯).comap toC = ℚ⟮z⟯ := by
    rw [lift_adjoin_simple]
    have : ℚ⟮((z' : P) : ℂ)⟯ = ℚ⟮z⟯.map toC := by rw [adjoin_map, Set.image_singleton]; rfl
    rw [this, comap_map]
  let M (i : ℕ) : IntermediateField ℚ ℝ := (lift (fixedField (J i))).comap toC
  have hM (i : ℕ) (hi : i ≤ d) : (M i).map toC = lift (fixedField (J i)) := by
    refine map_comap_eq_self ?_
    have h1 : fixedField (J i) ≤ ℚ⟮z'⟯ := by
      rw [← back ℚ⟮z'⟯]; exact anti (hHJ i hi)
    rintro _ ⟨y, hy, rfl⟩
    have : (y : ℂ) ∈ lift ℚ⟮z'⟯ := ⟨y, h1 hy, rfl⟩
    rw [lift_adjoin_simple] at this
    exact (adjoin_simple_le_iff.mpr ⟨z, rfl⟩ : ℚ⟮((z' : P) : ℂ)⟯ ≤ toC.fieldRange) this
  have hdeg (i : ℕ) (hi : i ≤ d) : finrank ℚ (M i) = (J i).index := by
    rw [((M i).equivMap toC).toLinearEquiv.finrank_eq, hM i hi, ← (deg (J i)).2.2]
    exact (liftAlgEquiv (fixedField (J i))).toLinearEquiv.finrank_eq.symm
  refine ⟨d, M, ?_, ?_, fun i hi => ?_⟩
  · have := hdeg 0 (Nat.zero_le d)
    rw [j0, Subgroup.index_top] at this
    exact finrank_eq_one_iff.mp this
  · change (lift (fixedField (J d))).comap toC = _
    rw [jd, back ℚ⟮z'⟯, hzr]
  · obtain ⟨-, le, hc⟩ := hJ i hi
    have hle : M i ≤ M (i + 1) := fun x hx => by
      obtain ⟨y, hy, e⟩ := hx
      exact ⟨y, anti le hy, e⟩
    refine ⟨hle, ?_⟩
    have h1 := finrank_bot_mul_relfinrank hle
    rw [relfinrank_eq_finrank_of_le hle, hdeg i hi.le, hdeg (i + 1) hi] at h1
    have h2 := (J i).index_mul_card.trans (J (i + 1)).index_mul_card.symm
    rw [hc, ← h1] at h2
    have p1 : 0 < (J i).index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
    have p2 : 0 < Nat.card (J (i + 1)) := Nat.card_pos
    refine (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos p1 p2) ?_).symm
    linarith

/-- `N` is Galois over `ℚ` and contains `z`. -/
theorem rootField_galois (z : ℝ) : IsGalois ℚ (rootField z) := by
  have : (minpoly ℚ z).IsSplittingField ℚ (rootField z) :=
    adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have : Normal ℚ (rootField z) := Normal.of_isSplittingField (minpoly ℚ z)
  exact { }

theorem mem_rootField (z : ℝ) (hz : IsAlgebraic ℚ z) : (z : ℂ) ∈ rootField z :=
  subset_adjoin ℚ _ (mem_rootSet.mpr ⟨minpoly.ne_zero hz.isIntegral, by
    rw [← toC_apply, aeval_algHom_apply, minpoly.aeval, map_zero]⟩)

/-! ### Step 4 -/

/-- Step 4. From (c) follows (a). -/
theorem constructible_of_chain (z : ℝ) (h : HasChain z) : Xmark z := by
  obtain ⟨r, M, h0, hr, step⟩ := h
  have t (i : ℕ) (hi : i ≤ r) : Tower (M i) := by
    induction i with
    | zero => rw [h0]; exact .start
    | succ i ih =>
      obtain ⟨le, h2⟩ := step i hi
      exact .step (extendScalars le) (ih (by omega)) h2
  exact (criterion z).mpr ⟨M r, t r le_rfl, hr ▸ mem_adjoin_simple_self ℚ z⟩

/-- From (b) to (a), for use elsewhere: if a finite Galois extension `P` of `ℚ` inside `ℂ` contains the
real number `z` and `[P : ℚ]` is a power of 2, then `z` can be constructed. -/
theorem constructible_of_galois (z : ℝ) (P : IntermediateField ℚ ℂ) [IsGalois ℚ P]
    (hP : ∃ n : ℕ, finrank ℚ P = 2 ^ n) (hz : (z : ℂ) ∈ P) : Xmark z :=
  constructible_of_chain z (chain_of_galois z P hP hz)

/-! ### Step 5 and the theorem -/

/-- `fld.reach.galois-criterion.proof`. For a real algebraic number `z` and the field `N` that all
complex roots of its minimal polynomial generate: (a) `z` can be constructed, (b) `[N : ℚ]` is a power
of 2, and (c) there is a chain of steps of degree 2 from `ℚ` to `ℚ(z)`, are equivalent. If `z` can be
constructed, then so can every real root of its minimal polynomial. -/
theorem galois_criterion (z : ℝ) (hz : IsAlgebraic ℚ z) :
    [Marked (.point z 0),
      ∃ n : ℕ, finrank ℚ (adjoin ℚ ((minpoly ℚ z).rootSet ℂ)) = 2 ^ n,
      ∃ (r : ℕ) (M : ℕ → IntermediateField ℚ ℝ), M 0 = ⊥ ∧ M r = ℚ⟮z⟯ ∧
        ∀ i < r, ∃ le : M i ≤ M (i + 1), finrank (M i) (extendScalars le) = 2].TFAE ∧
    (Marked (.point z 0) → ∀ z' : ℝ, aeval z' (minpoly ℚ z) = 0 → Marked (.point z' 0)) := by
  have bc (y : ℝ) (hy : IsAlgebraic ℚ y) (h : TwoPower (rootField y)) : HasChain y :=
    have := rootField_galois y
    chain_of_galois y (rootField y) h (mem_rootField y hy)
  refine ⟨?_, fun h z' hz' => ?_⟩
  · tfae_have 1 → 2 := degree_of_constructible z
    tfae_have 2 → 3 := bc z hz
    tfae_have 3 → 1 := constructible_of_chain z
    tfae_finish
  · -- `z'` has the same minimal polynomial, so `N` is the same
    have e : minpoly ℚ z' = minpoly ℚ z :=
      (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hz.isIntegral) hz'
        (minpoly.monic hz.isIntegral)).symm
    refine constructible_of_chain z' (bc z' ⟨_, minpoly.ne_zero hz.isIntegral, hz'⟩ ?_)
    rw [rootField, e]
    exact degree_of_constructible z h

end

end Arche.Lessons.Next.N3Reach.GaloisCriterion
