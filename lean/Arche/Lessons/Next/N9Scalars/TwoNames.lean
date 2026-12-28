import Arche.Lessons.Next.N9Scalars.Change
import Mathlib.Algebra.Module.LocalizedModule.Basic

/-! One relation over several rings (x.mod.scalars.two-names). -/

set_option autoImplicit false

namespace Arche.Lessons.Next.N9Scalars.TwoNames

open Module
open Arche.Lessons.Modules.FreeCoordinates (combination Generates)
open Arche.Lessons.First.W6Modules.Presented (relations combination_e fromFree fromFree_e
  fromFree_apply fromFree_ker)
open Change

noncomputable section

universe u v

/-! ### Steps 1 and 2 -/

/-- The relation `4 a = 6 b`, as the row `(4, -6)`. -/
def row : Fin 2 →₀ ℤ := Finsupp.single 0 4 - Finsupp.single 1 6

/-- The abelian group with the generators `a, b` and the one relation `4 a = 6 b`. -/
abbrev M := (Fin 2 →₀ ℤ) ⧸ Submodule.span ℤ {row}

/-- The generators: `gen 0 = a` and `gen 1 = b`. -/
def gen (i : Fin 2) : M := Submodule.Quotient.mk (Finsupp.single i 1)

theorem class_eq (c : Fin 2 →₀ ℤ) : (Submodule.Quotient.mk c : M) = combination gen c := by
  conv_lhs => rw [← combination_e c]
  exact Arche.Lessons.Modules.FreeCoordinates.map_combination
    (b := Arche.Lessons.First.W6Modules.Presented.e ℤ (Fin 2)) (Submodule.span ℤ {row}).mkQ c

theorem generates : Generates ℤ gen := fun m => by
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  exact ⟨c, (class_eq c).symm⟩

theorem all_relations : Submodule.span ℤ {row} = relations ℤ gen := by
  ext c
  change _ ↔ combination gen c = 0
  rw [← class_eq, Submodule.Quotient.mk_eq_zero]

/-- `4 a = 6 b`. -/
theorem relation : (4 : ℤ) • gen 0 = (6 : ℤ) • gen 1 := by
  rw [← sub_eq_zero, gen, gen, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
    ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
  convert Submodule.mem_span_singleton_self row using 1
  simp [row]

section Field
variable (K : Type) [Field K]

/-- The row `(4, -6)` over `K`. -/
theorem mapped_row : mapped (Int.castRingHom K) row =
    Finsupp.single 0 (4 : K) - Finsupp.single 1 (6 : K) := by
  ext i
  fin_cases i <;> simp [mapped, row]

/-- Step 1. `K ⊗ M` is the vector space with two generators and the relation `4a - 6b = 0`. Its
dimension is `2` if the row `(4, -6)` is `0` in `K`, and otherwise it is `1`. -/
theorem dimension [Decidable ((4 : K) = 0 ∧ (6 : K) = 0)] :
    finrank K (Extended (Int.castRingHom K) M) = if (4 : K) = 0 ∧ (6 : K) = 0 then 2 else 1 := by
  obtain ⟨E, -⟩ := presentation (Int.castRingHom K) generates {row} all_relations
  rw [← E.finrank_eq]
  have total := (imposed (Int.castRingHom K) (Fin 2) {row}).finrank_quotient_add_finrank
  rw [finrank_finsupp_self, Fintype.card_fin] at total
  rw [imposed, Set.image_singleton, mapped_row] at total ⊢
  have zero_iff : (Finsupp.single 0 (4 : K) - Finsupp.single 1 (6 : K) : Fin 2 →₀ K) = 0 ↔
      (4 : K) = 0 ∧ (6 : K) = 0 := by
    constructor
    · intro h
      have h0 := DFunLike.congr_fun h 0
      have h1 := DFunLike.congr_fun h 1
      simp only [sub_apply, Finsupp.single_apply] at h0 h1
      exact ⟨by simpa using h0, by simpa using h1⟩
    · rintro ⟨h4, h6⟩
      rw [h4, h6, Finsupp.single_zero, Finsupp.single_zero, sub_zero]
  split_ifs with h
  · rw [zero_iff.mpr h, Submodule.span_singleton_eq_bot.mpr rfl, finrank_bot] at total
    rw [zero_iff.mpr h, Submodule.span_singleton_eq_bot.mpr rfl]
    omega
  · rw [finrank_span_singleton (fun e => h (zero_iff.mp e))] at total
    omega

end Field

/-- Step 1 for `ℤ/p`: `p` divides both `4` and `6` only for `p = 2`. -/
theorem dimension_prime (p : ℕ) [Fact p.Prime] :
    finrank (ZMod p) (Extended (Int.castRingHom (ZMod p)) M) = if p = 2 then 2 else 1 := by
  classical
  rw [dimension]
  refine if_congr ?_ rfl rfl
  have h4 : (4 : ZMod p) = 0 ↔ p ∣ 4 := by rw [← ZMod.natCast_eq_zero_iff]; norm_cast
  have h6 : (6 : ZMod p) = 0 ↔ p ∣ 6 := by rw [← ZMod.natCast_eq_zero_iff]; norm_cast
  rw [h4, h6]
  constructor
  · rintro ⟨a, b⟩
    exact (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp ((Nat.dvd_sub b a))
  · rintro rfl
    exact ⟨by norm_num, by norm_num⟩

theorem dimension_rat : finrank ℚ (Extended (Int.castRingHom ℚ) M) = 1 := by
  classical
  rw [dimension]
  exact ite_eq_right (by norm_num)

/-- Step 2. The homomorphism `M → ℤ/2` with `a ↦ 0` and `b ↦ 1`. -/
theorem to_two : ∃ h : M →ₗ[ℤ] ZMod 2, h (gen 0) = 0 ∧ h (gen 1) = 1 := by
  refine ⟨(Submodule.span ℤ {row}).liftQ (fromFree ![0, 1]) ?_, ?_, ?_⟩
  · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, row, map_sub,
      fromFree_apply, fromFree_apply, combination, combination,
      Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    change (4 : ℤ) • (0 : ZMod 2) - (6 : ℤ) • (1 : ZMod 2) = 0
    decide
  · exact fromFree_e _ 0
  · exact fromFree_e _ 1

/-- Step 2. `c = 2a - 3b` is not `0`, but `2c = 0`, and so `1 ⊗ c = ½ ⊗ 2c = 0`. -/
theorem lost_element :
    (2 : ℤ) • gen 0 - (3 : ℤ) • gen 1 ≠ 0 ∧
    el (Int.castRingHom ℚ) 1 ((2 : ℤ) • gen 0 - (3 : ℤ) • gen 1) = 0 := by
  constructor
  · intro e
    obtain ⟨h, h0, h1⟩ := to_two
    have := congrArg h e
    rw [map_sub, map_smul, map_smul, h0, h1, map_zero] at this
    revert this; decide
  · have two : (2 : ℤ) • ((2 : ℤ) • gen 0 - (3 : ℤ) • gen 1) = 0 := by
      rw [smul_sub, smul_smul, smul_smul, sub_eq_zero]; exact relation
    have half : (1 : ℚ) = 1 / 2 * Int.castRingHom ℚ 2 := by norm_num
    rw [half, el_balance, two, el_zero]

/-! ### Step 3 -/

section Fractions
variable {R : Type*} [CommRing R] (D : Submonoid R) {N : Type*} [AddCommGroup N] [Module R N]

/-- Step 3. `m ↦ m/1` is `R`-linear. -/
def toFractions : N →ₛₗ[algebraMap R (Localization D)] LocalizedModule D N where
  toFun m := LocalizedModule.mk m 1
  map_add' m n := by rw [LocalizedModule.mk_add_mk, one_smul, one_smul, one_mul]
  map_smul' r m := by
    rw [← Localization.mk_one_eq_algebraMap, LocalizedModule.mk_smul_mk, one_mul]

/-- Step 3. `(1/(u t)) ⊗ (u m) = (1/t) ⊗ m`. -/
theorem cancel (u t : D) (m : N) :
    el (algebraMap R (Localization D)) (Localization.mk 1 (u * t)) ((u : R) • m) =
      el (algebraMap R (Localization D)) (Localization.mk 1 t) m := by
  rw [← el_balance, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul, one_mul, mul_one]
  congr 1
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp [mul_comm]⟩

/-- Step 3. `(r/s) ⊗ m = (1/s) ⊗ r m`. -/
theorem numerator (r : R) (s : D) (m : N) :
    el (algebraMap R (Localization D)) (Localization.mk r s) m =
      el (algebraMap R (Localization D)) (Localization.mk 1 s) (r • m) := by
  rw [← el_balance, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul, one_mul, mul_one]

/-- Step 3. `H(m/s) = (1/s) ⊗ m` is well defined: if `u s' m = u s m'`, then
`(1/s) ⊗ m = (1/(u s s')) ⊗ u s' m = (1/(u s s')) ⊗ u s m' = (1/s') ⊗ m'`. -/
theorem same {m m' : N} {s s' : D}
    (h : (LocalizedModule.mk m s : LocalizedModule D N) = LocalizedModule.mk m' s') :
    el (algebraMap R (Localization D)) (Localization.mk 1 s) m =
      el (algebraMap R (Localization D)) (Localization.mk 1 s') m' := by
  obtain ⟨u, hu⟩ := LocalizedModule.mk_eq.mp h
  have hu' : ((u * s' : D) : R) • m = ((u * s : D) : R) • m' := by
    rw [Submonoid.coe_mul, Submonoid.coe_mul, mul_smul, mul_smul]; exact hu
  rw [← cancel D (u * s') s m, hu', ← cancel D (u * s) s' m',
    show u * s' * s = u * s * s' by rw [mul_right_comm]]

/-- Step 3. `D⁻¹R ⊗_R N ≅ D⁻¹N` by `(r/s) ⊗ m ↦ (r m)/s`. -/
theorem fractions :
    ∃ E : Extended (algebraMap R (Localization D)) N ≃ₗ[Localization D] LocalizedModule D N,
      ∀ (r : R) (s : D) (m : N),
        E (el _ (Localization.mk r s) m) = LocalizedModule.mk (r • m) s := by
  let G := extendMap (toFractions D (N := N))
  have hG (r : R) (s : D) (m : N) :
      G (el _ (Localization.mk r s) m) = LocalizedModule.mk (r • m) s := by
    refine (extendMap_el _ _ _).trans ?_
    change Localization.mk r s • LocalizedModule.mk m 1 = _
    rw [LocalizedModule.mk_smul_mk, mul_one]
  have name (z : LocalizedModule D N) : ∃ (m : N) (s : D), LocalizedModule.mk m s = z := by
    induction z with
    | h m s => exact ⟨m, s, rfl⟩
  choose num den hz using name
  let H (z : LocalizedModule D N) : Extended (algebraMap R (Localization D)) N :=
    el _ (Localization.mk 1 (den z)) (num z)
  have hH (m : N) (s : D) : H (LocalizedModule.mk m s) = el _ (Localization.mk 1 s) m :=
    same D (hz _)
  have GH (z : LocalizedModule D N) : G (H z) = z := by rw [hG, one_smul, hz]
  -- `H` is additive
  have hadd (z w : LocalizedModule D N) : H (z + w) = H z + H w := by
    obtain ⟨m, s, rfl⟩ : ∃ m s, LocalizedModule.mk m s = z := ⟨_, _, hz z⟩
    obtain ⟨m', s', rfl⟩ : ∃ m s, LocalizedModule.mk m s = w := ⟨_, _, hz w⟩
    rw [LocalizedModule.mk_add_mk, hH, hH, hH, el_add]
    congr 1
    · rw [mul_comm]; exact cancel D s' s m
    · exact cancel D s s' m'
  let H' := AddMonoidHom.mk' H hadd
  have HG : H'.comp G.toAddMonoidHom = AddMonoidHom.id _ := el_ext fun x m => by
    induction x using Localization.induction_on with
    | H y =>
      change H (G (el _ (Localization.mk y.1 y.2) m)) = el _ (Localization.mk y.1 y.2) m
      rw [hG, hH, ← numerator]
  exact ⟨{ G with invFun := H, left_inv := fun x => DFunLike.congr_fun HG x, right_inv := GH }, hG⟩

end Fractions

/-- x.mod.scalars.two-names.solution, parts (a), (b) and (c). `M` is the group with the generators
`gen 0 = a`, `gen 1 = b` and the relation `4a = 6b`. -/
theorem two_names :
    (Generates ℤ gen ∧ Submodule.span ℤ {row} = relations ℤ gen) ∧
    (∀ (p : ℕ) [Fact p.Prime],
      finrank (ZMod p) (Extended (Int.castRingHom (ZMod p)) M) = if p = 2 then 2 else 1) ∧
    finrank ℚ (Extended (Int.castRingHom ℚ) M) = 1 ∧
    (¬ Function.Injective fun m : M => el (Int.castRingHom ℚ) 1 m) ∧
    ((2 : ℤ) • gen 0 - (3 : ℤ) • gen 1 ≠ 0 ∧
      el (Int.castRingHom ℚ) 1 ((2 : ℤ) • gen 0 - (3 : ℤ) • gen 1) = 0) ∧
    ∀ (R : Type u) [CommRing R] (D : Submonoid R) (N : Type v) [AddCommGroup N] [Module R N],
      ∃ E : Extended (algebraMap R (Localization D)) N ≃ₗ[Localization D] LocalizedModule D N,
        ∀ (r : R) (s : D) (m : N),
          E (el _ (Localization.mk r s) m) = LocalizedModule.mk (r • m) s :=
  ⟨⟨generates, all_relations⟩, fun p _ => dimension_prime p, dimension_rat,
    fun h => lost_element.1 (h (lost_element.2.trans (el_zero _ _).symm)), lost_element,
    fun _ _ D _ _ _ => fractions D⟩

end

end Arche.Lessons.Next.N9Scalars.TwoNames
