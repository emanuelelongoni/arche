import Arche.Lessons.Species.Plethysm
import Arche.Lessons.Species.RootCuts
import Arche.Lessons.Species.SumProduct

/-! Trees, rooted trees and trees with a marked edge, and the numbers of trees without labels. -/

namespace Arche.Lessons.Species.Dissymmetry
open Shared Shared.Joyal CycleProducts CycleIndex Plethysm ParentMaps Markings EdgeCuts RootCuts
open Molecular Equiv Finset PowerSeries
noncomputable section
set_option linter.unusedSectionVars false

variable {F G H : Joyal}

/-! ### The cycle index series under isomorphisms -/

lemma Z_iso (e : Iso F G) : Z F = Z G := by
  classical
  have f {n : ℕ} (σ : Perm (Fin n)) : fix F σ = fix G σ :=
    Nat.card_congr ((e.app (Fin n)).subtypeEquiv fun a => by
      rw [← e.nat]; exact (e.app (Fin n)).injective.eq_iff.symm)
  ext m
  simp only [coeff_Z, average, f]

lemma unlabelled_iso (e : Iso F G) : unlabelled F = unlabelled G := by
  rw [unlabelled_eq, unlabelled_eq, Z_iso e]

lemma unlabelled_add : unlabelled (add F G) = unlabelled F + unlabelled G := by
  rw [unlabelled_eq, unlabelled_eq, unlabelled_eq, Z_add]
  exact MvPowerSeries.subst_add hasSubst_powers _ _

lemma unlabelled_mul : unlabelled (mul F G) = unlabelled F * unlabelled G := by
  rw [unlabelled_eq, unlabelled_eq, unlabelled_eq, Z_mul]
  exact MvPowerSeries.subst_mul hasSubst_powers _ _

lemma cycleProd_one {R : Type} [CommSemiring R] (g : ℕ+ → R) (n : ℕ) :
    cycleProd g (1 : Perm (Fin n)) = g 1 ^ n := by
  classical
  have := Fintype.ofFinite (Cycles (1 : Perm (Fin n)))
  have l (q : Cycles (1 : Perm (Fin n))) : len 1 q = 1 := by
    induction q using Quotient.inductionOn with
    | _ x => exact PNat.eq ((SetSeries.len_eq_one 1 x).mp (by simp))
  have h := sum_len (1 : Perm (Fin n))
  simp only [l, finsum_eq_sum_of_fintype, PNat.one_coe, sum_const, smul_eq_mul, mul_one,
    Nat.card_fin] at h
  simp only [cycleProd, l, finprod_eq_prod_of_fintype, prod_const, h]

/-- `Z_{E_2} = (p_1² + p_2) / 2`. -/
lemma Z_pairs : Z pairs = MvPowerSeries.C (1 / 2 : ℚ) *
    (MvPowerSeries.X 1 ^ 2 + MvPowerSeries.X 2) := by
  classical
  ext m
  change ∑ᶠ n, average pairs n (fun σ => MvPowerSeries.coeff m (cycleProd MvPowerSeries.X σ)) = _
  rw [finsum_eq_single _ 2]
  · have f (σ : Perm (Fin 2)) : fix pairs σ = 1 := by
      have : Unique {a : pairs.Str (Fin 2) // pairs.map σ a = a} :=
        ⟨⟨⟨⟨Nat.card_fin 2⟩, rfl⟩⟩, fun _ => rfl⟩
      exact Nat.card_unique
    have two : (univ : Finset (Perm (Fin 2))) = {1, swap 0 1} := by decide
    have s : cycleProd MvPowerSeries.X (swap 0 1 : Perm (Fin 2)) =
        (MvPowerSeries.X 2 : MvPowerSeries ℕ+ ℚ) := by
      refine cycleProd_transitive _ _ (fun x y => ?_) 2 (by simp)
      by_cases h : x = y
      · exact ⟨0, by simpa using h⟩
      · refine ⟨1, ?_⟩
        rw [zpow_one]
        revert x y; decide
    simp only [average, f, finsum_eq_sum_of_fintype, two]
    rw [sum_insert (by decide), sum_singleton, s, cycleProd_one, MvPowerSeries.coeff_C_mul, map_add]
    norm_num
  · intro n hn
    have f (σ : Perm (Fin n)) : fix pairs σ = 0 :=
      Nat.card_eq_zero.mpr (.inl ⟨fun a => hn ((Nat.card_fin n).symm.trans a.1.1)⟩)
    simp [average, f]

/-- `X` has one unlabelled structure. -/
lemma unlabelled_point : unlabelled point = X := by
  ext n
  rw [unlabelled, coeff_mk, coeff_X]
  split_ifs with h
  · subst h
    have s : Subsingleton (point.Str (Fin 1)) := ⟨point_ext⟩
    have : Unique (MulAction.orbitRel.Quotient (Perm (Fin 1)) (point.Str (Fin 1))) :=
      ⟨⟨Quotient.mk _ ⟨Nat.card_fin 1⟩⟩, fun q => q.inductionOn fun a => by
        rw [Subsingleton.elim a ⟨Nat.card_fin 1⟩]; rfl⟩
    rw [Nat.card_unique, Nat.cast_one]
  · have : IsEmpty (MulAction.orbitRel.Quotient (Perm (Fin n)) (point.Str (Fin n))) :=
      ⟨fun q => q.inductionOn fun a => h ((Nat.card_fin n).symm.trans a.1)⟩
    rw [Nat.card_eq_zero.mpr (.inl this), Nat.cast_zero]

/-- Isomorphic species can be substituted. -/
def compRight (F : Joyal) (e : Iso G H) : Iso (comp F G) (comp F H) :=
  ⟨fun _ _ => Equiv.sigmaCongrRight fun s => Equiv.prodCongr (Equiv.refl _)
      (Equiv.piCongrRight fun q => e.app (Block s q)),
    fun _ _ => Sigma.ext rfl (heq_of_eq (Prod.ext rfl (funext fun _ => e.nat _ _)))⟩

/-! ### Step 3: the two species with a marked edge -/

/-- `a^→ ≅ A · A`. -/
def directedIso : Iso directed (mul rooted rooted) :=
  (forestsDirected.symm.trans productForests.symm).trans (SumProduct.mulCongr mapsRooted mapsRooted)

/-- `a^- ≅ E_2 ∘ A`. -/
def edgedIso : Iso edged (comp pairs rooted) :=
  ((pairsEdged.symm.trans forestPairsIso).trans (forestsIso (· = 2)).symm).trans
    (compRight pairs mapsRooted)

/-- There is no rooted tree without vertices. -/
lemma rooted_empty : rooted.count 0 = 0 :=
  Nat.card_eq_zero.mpr (.inl ⟨fun t => t.1.2.elim0⟩)

lemma maps_empty : maps.count 0 = 0 := (mapsRooted.count_eq 0).trans rooted_empty

lemma unlabelled_edged : unlabelled edged = C (1 / 2 : ℚ) *
    (unlabelled rooted ^ 2 + (unlabelled rooted).subst (X ^ 2 : ℚ⟦X⟧)) := by
  have hu : MvPowerSeries.HasSubst fun K : ℕ+ => MvPowerSeries.subst powers (spread rooted K) := by
    have := (hasSubst_outer rooted_empty).comp hasSubst_powers
    simpa only [MvPowerSeries.coe_substAlgHom] using this
  rw [unlabelled_iso edgedIso, unlabelled_eq, Z_comp rooted_empty,
    MvPowerSeries.subst_comp_subst_apply (hasSubst_outer rooted_empty) hasSubst_powers, Z_pairs]
  have one : PowerSeries.subst (X ^ ((1 : ℕ+) : ℕ) : ℚ⟦X⟧) (unlabelled rooted) =
      unlabelled rooted := by
    ext n
    rw [coeff_subst_X_pow (by decide)]
    simp
  refine (MvPowerSeries.subst_mul hu _ _).trans ?_
  rw [MvPowerSeries.subst_add hu, MvPowerSeries.subst_pow hu, MvPowerSeries.subst_X hu,
    MvPowerSeries.subst_X hu, subst_spread, subst_spread, one]
  exact congrArg (· * _) (MvPowerSeries.subst_C _)

/-- Step 3. The series of the trees without labels. -/
theorem series : unlabelled trees = unlabelled rooted - C (1 / 2 : ℚ) * unlabelled rooted ^ 2 +
    C (1 / 2 : ℚ) * (unlabelled rooted).subst (X ^ 2 : ℚ⟦X⟧) := by
  have h := unlabelled_iso dissymmetryIso
  rw [unlabelled_add, unlabelled_add, unlabelled_edged, unlabelled_iso directedIso,
    unlabelled_mul] at h
  have half : C (1 / 2 : ℚ) + C (1 / 2 : ℚ) = (1 : ℚ⟦X⟧) := by
    rw [← map_add]; norm_num
  linear_combination -h + unlabelled rooted ^ 2 * half

/-! ### The numbers of rooted trees -/

/-- `Ã(x) = x exp(Ã(x) + Ã(x²)/2 + Ã(x³)/3 + ⋯)`. -/
lemma rooted_equation : unlabelled rooted = X * (exp ℚ).subst (multisets rooted) := by
  have e : Iso (ofSize fun _ => True) sets :=
    ⟨fun U _ => ⟨fun _ => (), fun _ => ⟨trivial⟩, fun _ => ofSize_ext (D := fun _ => True) _ _, fun _ => rfl⟩,
      fun _ _ => rfl⟩
  have h : Z (comp (ofSize fun _ => True) maps) = Z (comp sets maps) := by
    rw [Z_comp maps_empty, Z_comp maps_empty, Z_iso e]
  have h' : unlabelled (forests fun _ => True) = unlabelled (comp sets rooted) := by
    rw [← unlabelled_iso (forestsIso _), unlabelled_eq, h, ← unlabelled_eq,
      unlabelled_iso (compRight sets mapsRooted)]
  rw [← unlabelled_sets rooted_empty, ← h', ← unlabelled_point, ← unlabelled_mul,
    unlabelled_iso rootIso, unlabelled_iso mapsRooted]

/-- The coefficients of `T(x) + T(x²)/2 + T(x³)/3 + ⋯`. -/
lemma coeff_multisets (G : Joyal) (n : ℕ) (hn : n ≠ 0) : coeff n (multisets G) =
    ∑ k ∈ range n, 1 / ((k + 1 : ℕ) : ℚ) *
      if k + 1 ∣ n then coeff (n / (k + 1)) (unlabelled G) else 0 := by
  classical
  rw [multisets, coeff_mk, finsum_eq_sum_of_support_subset (s := (range n).image Nat.succPNat)]
  · rw [sum_image fun a _ b _ h => Nat.succPNat_injective h]
    refine sum_congr rfl fun k _ => ?_
    rw [coeff_subst_X_pow (PNat.ne_zero _)]
    rfl
  · intro k hk
    rw [Function.mem_support, coeff_subst_X_pow k.ne_zero] at hk
    have d : (k : ℕ) ∣ n := by by_contra d; simp [d] at hk
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) d
    have pos := k.pos
    refine mem_coe.mpr (mem_image.mpr ⟨k.natPred, mem_range.mpr ?_, k.succPNat_natPred⟩)
    rw [PNat.natPred]; omega

/-- The recursion for the coefficients of the exponential. -/
lemma exp_recursion {M : ℚ⟦X⟧} (hM : constantCoeff M = 0) (n : ℕ) :
    (n + 1 : ℚ) * coeff (n + 1) ((exp ℚ).subst M) = ∑ p ∈ antidiagonal n,
      ((p.1 + 1 : ℚ) * coeff (p.1 + 1) M) * coeff p.2 ((exp ℚ).subst M) := by
  have h : derivative ((exp ℚ).subst M) = derivative M * (exp ℚ).subst M := by
    rw [derivative_subst (.of_constantCoeff_zero' hM), derivative_exp, mul_comm]
  have h := congrArg (coeff n) h
  rw [coeff_mul, coeff_derivative] at h
  rw [mul_comm, h]
  exact sum_congr rfl fun p _ => by rw [coeff_derivative, mul_comm (coeff _ M)]

/-- The first terms `x + x² + 2x³ + 4x⁴ + 9x⁵ + 20x⁶ + 48x⁷` of `Ã`. -/
lemma rooted_numbers : coeff 0 (unlabelled rooted) = 0 ∧ coeff 1 (unlabelled rooted) = 1 ∧
    coeff 2 (unlabelled rooted) = 1 ∧ coeff 3 (unlabelled rooted) = 2 ∧
    coeff 4 (unlabelled rooted) = 4 ∧ coeff 5 (unlabelled rooted) = 9 ∧
    coeff 6 (unlabelled rooted) = 20 ∧ coeff 7 (unlabelled rooted) = 48 := by
  have next (n : ℕ) : coeff (n + 1) (unlabelled rooted) =
      coeff n ((exp ℚ).subst (multisets rooted)) := by
    conv_lhs => rw [rooted_equation]
    exact coeff_succ_X_mul _ _
  have t0 : coeff 0 (unlabelled rooted) = 0 := by rw [rooted_equation]; simp
  have M0 : constantCoeff (multisets rooted) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, multisets, coeff_mk]
    refine finsum_eq_zero_of_forall_eq_zero fun k => ?_
    rw [coeff_subst_X_pow k.ne_zero, ite_eq_left (dvd_zero _), Nat.zero_div, t0, map_zero, mul_zero]
  have t1 : coeff 1 (unlabelled rooted) = 1 := by
    rw [next, coeff_subst' (.of_constantCoeff_zero' M0), finsum_eq_single _ 0]
    · simp
    · intro d hd
      rw [coeff_zero_eq_constantCoeff_apply (multisets rooted ^ d), map_pow, M0, zero_pow hd,
        smul_zero]
  have m1 : coeff 1 (multisets rooted) = 1 := by
    rw [coeff_multisets _ _ (by norm_num)]
    norm_num [sum_range_succ, t0, t1]
  have t2 : coeff 2 (unlabelled rooted) = 1 := by
    have h := exp_recursion M0 0
    norm_num [Nat.antidiagonal_succ, ← next, m1, t1] at h
    linarith
  have m2 : coeff 2 (multisets rooted) = 3 / 2 := by
    rw [coeff_multisets _ _ (by norm_num)]
    norm_num [sum_range_succ, t0, t1, t2]
  have t3 : coeff 3 (unlabelled rooted) = 2 := by
    have h := exp_recursion M0 1
    norm_num [Nat.antidiagonal_succ, ← next, m1, m2, t1, t2] at h
    linarith
  have m3 : coeff 3 (multisets rooted) = 7 / 3 := by
    rw [coeff_multisets _ _ (by norm_num)]
    norm_num [sum_range_succ, t0, t1, t2, t3]
  have t4 : coeff 4 (unlabelled rooted) = 4 := by
    have h := exp_recursion M0 2
    norm_num [Nat.antidiagonal_succ, ← next, m1, m2, m3, t1, t2, t3] at h
    linarith
  have m4 : coeff 4 (multisets rooted) = 19 / 4 := by
    rw [coeff_multisets _ _ (by norm_num)]
    norm_num [sum_range_succ, t0, t1, t2, t3, t4]
  have t5 : coeff 5 (unlabelled rooted) = 9 := by
    have h := exp_recursion M0 3
    norm_num [Nat.antidiagonal_succ, ← next, m1, m2, m3, m4, t1, t2, t3, t4] at h
    linarith
  have m5 : coeff 5 (multisets rooted) = 46 / 5 := by
    rw [coeff_multisets _ _ (by norm_num)]
    norm_num [sum_range_succ, t0, t1, t2, t3, t4, t5]
  have t6 : coeff 6 (unlabelled rooted) = 20 := by
    have h := exp_recursion M0 4
    norm_num [Nat.antidiagonal_succ, ← next, m1, m2, m3, m4, m5, t1, t2, t3, t4, t5] at h
    linarith
  have m6 : coeff 6 (multisets rooted) = 43 / 2 := by
    rw [coeff_multisets _ _ (by norm_num)]
    norm_num [sum_range_succ, t0, t1, t2, t3, t4, t5, t6]
  have t7 : coeff 7 (unlabelled rooted) = 48 := by
    have h := exp_recursion M0 5
    norm_num [Nat.antidiagonal_succ, ← next, m1, m2, m3, m4, m5, m6, t1, t2, t3, t4, t5, t6] at h
    linarith
  exact ⟨t0, t1, t2, t3, t4, t5, t6, t7⟩

/-- The first terms of the series of trees without labels. -/
lemma tree_numbers : (List.range 8).map (fun n =>
    Nat.card (MulAction.orbitRel.Quotient (Perm (Fin n)) (trees.Str (Fin n)))) =
      [0, 1, 1, 1, 2, 3, 6, 11] := by
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7⟩ := rooted_numbers
  have e (n : ℕ) : (Nat.card (MulAction.orbitRel.Quotient (Perm (Fin n)) (trees.Str (Fin n))) : ℚ) =
      coeff n (unlabelled trees) := by rw [unlabelled, coeff_mk]
  have c (n : ℕ) : coeff n (unlabelled trees) = coeff n (unlabelled rooted) -
      1 / 2 * ∑ p ∈ antidiagonal n, coeff p.1 (unlabelled rooted) * coeff p.2 (unlabelled rooted) +
      1 / 2 * if 2 ∣ n then coeff (n / 2) (unlabelled rooted) else 0 := by
    rw [series, map_add, map_sub, coeff_C_mul, coeff_C_mul, pow_two, coeff_mul,
      coeff_subst_X_pow two_ne_zero]
    rfl
  have h (n v : ℕ) (h : coeff n (unlabelled trees) = v) :
      Nat.card (MulAction.orbitRel.Quotient (Perm (Fin n)) (trees.Str (Fin n))) = v := by
    exact_mod_cast (e n).trans h
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons,
    List.map_nil]
  rw [h 0 0, h 1 1, h 2 1, h 3 1, h 4 2, h 5 3, h 6 6, h 7 11] <;> rw [c] <;>
    norm_num [Nat.antidiagonal_succ, t0, t1, t2, t3, t4, t5, t6, t7]

/-- `comb.species.dissymmetry.proof`. Here `trees`, `rooted`, `edged` and `directed` are the species
of trees, of trees with a marked vertex, with a marked edge, and with a marked edge that has a
direction, and `unlabelled F` is the series that counts the classes of structures without labels. -/
theorem dissymmetry :
    Nonempty (Iso (add rooted edged) (add trees directed)) ∧
    Nonempty (Iso directed (mul rooted rooted)) ∧ Nonempty (Iso edged (comp pairs rooted)) ∧
    unlabelled trees = unlabelled rooted - C (1 / 2 : ℚ) * unlabelled rooted ^ 2 +
      C (1 / 2 : ℚ) * (unlabelled rooted).subst (X ^ 2 : ℚ⟦X⟧) ∧
    (List.range 8).map (fun n =>
      Nat.card (MulAction.orbitRel.Quotient (Perm (Fin n)) (trees.Str (Fin n)))) =
        [0, 1, 1, 1, 2, 3, 6, 11] :=
  ⟨⟨dissymmetryIso⟩, ⟨directedIso⟩, ⟨edgedIso⟩, series, tree_numbers⟩

end
end Arche.Lessons.Species.Dissymmetry
