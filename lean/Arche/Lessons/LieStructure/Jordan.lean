import Arche.Lessons.LieAlgebras.Semisimple
import Arche.Lessons.LieStructure.Shared

namespace Arche.Lessons.LieStructure.Jordan
open Module Polynomial LieAlgebra LieAlgebras.Semisimple Shared
attribute [local instance 100] LieRing.ofAssociativeRing

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]

/-- The rule of a derivation, for a linear map. -/
def Leibniz (D : End ℂ L) : Prop := ∀ x y, D ⁅x, y⁆ = ⁅D x, y⁆ + ⁅x, D y⁆

lemma leibniz_ad (z : L) : Leibniz (ad ℂ L z) := fun x y => by
  simp only [ad_apply]; exact leibniz_lie z x y

/-- For a derivation `[D, ad x] = ad (D x)`. -/
lemma bracket {D : End ℂ L} (h : Leibniz D) (x : L) : D * ad ℂ L x - ad ℂ L x * D = ad ℂ L (D x) := by
  ext y
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, ad_apply, h x y]
  abel

section Generalised
/-- Step 2: the formula for `(D - a - b)^m [y, z]`. -/
lemma power {D : End ℂ L} (h : Leibniz D) (a b : ℂ) (m : ℕ) (y z : L) :
    ((D - algebraMap ℂ _ (a + b)) ^ m) ⁅y, z⁆ = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m,
      m.choose ij.1 • ⁅((D - algebraMap ℂ _ a) ^ ij.1) y, ((D - algebraMap ℂ _ b) ^ ij.2) z⁆ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have one (u v : L) : (D - algebraMap ℂ _ (a + b)) ⁅u, v⁆ =
        ⁅u, (D - algebraMap ℂ _ b) v⁆ + ⁅(D - algebraMap ℂ _ a) u, v⁆ := by
      simp only [LinearMap.sub_apply, Module.algebraMap_end_apply, h u v, lie_sub, sub_lie,
        lie_smul, smul_lie]
      module
    rw [Finset.sum_antidiagonal_choose_succ_nsmul (fun i j =>
      ⁅((D - algebraMap ℂ _ a) ^ i) y, ((D - algebraMap ℂ _ b) ^ j) z⁆) m]
    rw [pow_succ', mul_apply_eq_comp, ih, map_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    rintro ⟨i, j⟩ hij
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    have cs : m.choose j = m.choose i := by
      rw [← hij, Nat.choose_symm_add]
    simp only [map_nsmul, one, pow_succ', mul_apply_eq_comp, cs, smul_add]

variable [FiniteDimensional ℂ L]

/-- Step 2: the eigenspace of the diagonalisable part is the generalised eigenspace. -/
lemma eigen {D S N : End ℂ L} (e : D = S + N) (hS : Diag S) (hN : IsNilpotent N) (c : Commute S N)
    (a : ℂ) (y : L) : S y = a • y ↔ ∃ m : ℕ, ((D - algebraMap ℂ _ a) ^ m) y = 0 := by
  have cD : Commute D N := by rw [e]; exact c.add_left (Commute.refl N)
  obtain ⟨k, hk⟩ := hN
  constructor
  · intro hy
    have pw (m : ℕ) : ((D - algebraMap ℂ _ a) ^ m) y = (N ^ m) y := by
      induction m with
      | zero => rfl
      | succ m ih =>
        have cm : S ((N ^ m) y) = a • (N ^ m) y := by
          rw [← mul_apply_eq_comp, (c.pow_right m).eq, mul_apply_eq_comp, hy, map_smul]
        rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_apply_eq_comp, e]
        simp [cm]
    exact ⟨k, by rw [pw, hk]; rfl⟩
  · rintro ⟨m, hm⟩
    have h1 : y ∈ D.genEigenspace a m := End.mem_genEigenspace_nat.mpr hm
    have h2 : y ∈ (-N).genEigenspace 0 k := by
      rw [End.mem_genEigenspace_nat, zero_smul, sub_zero, neg_pow, hk, mul_zero]
      rfl
    have h3 := End.genEigenspace_inf_le_add D (-N) a 0 m k cD.neg_right ⟨h1, h2⟩
    rw [show D + -N = S by rw [e]; abel, add_zero] at h3
    have h4 : y ∈ S.maxGenEigenspace a := (S.genEigenspace a).monotone le_top h3
    rw [((diag_iff S).mp hS).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace] at h4
    exact End.mem_eigenspace_iff.mp h4

/-- Step 2: the two parts of a derivation are derivations. -/
theorem parts_leibniz {D S N : End ℂ L} (h : Leibniz D) (e : D = S + N) (hS : Diag S)
    (hN : IsNilpotent N) (c : Commute S N) : Leibniz S ∧ Leibniz N := by
  have eig (a b : ℂ) (y z : L) (hy : S y = a • y) (hz : S z = b • z) :
      S ⁅y, z⁆ = (a + b) • ⁅y, z⁆ := by
    obtain ⟨p, hp⟩ := (eigen e hS hN c a y).mp hy
    obtain ⟨q, hq⟩ := (eigen e hS hN c b z).mp hz
    refine (eigen e hS hN c _ _).mpr ⟨p + q, ?_⟩
    rw [power h]
    apply Finset.sum_eq_zero
    rintro ⟨i, j⟩ hij
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    rcases Nat.lt_or_ge i p with hi | hi
    · have z0 : ((D - algebraMap ℂ _ b) ^ j) z = 0 := by
        rw [show j = (j - q) + q by omega, pow_add, mul_apply_eq_comp, hq, map_zero]
      rw [z0, lie_zero, smul_zero]
    · have y0 : ((D - algebraMap ℂ _ a) ^ i) y = 0 := by
        rw [show i = (i - p) + p by omega, pow_add, mul_apply_eq_comp, hp, map_zero]
      rw [y0, zero_lie, smul_zero]
  have hSL : Leibniz S := by
    have all (x : L) : x ∈ ⨆ a : ℂ, S.eigenspace a := by rw [hS]; trivial
    intro y z
    induction all y using Submodule.iSup_induction' with
    | mem a y hy =>
      induction all z using Submodule.iSup_induction' with
      | mem b z hz =>
        rw [End.mem_eigenspace_iff] at hy hz
        rw [eig a b y z hy hz, hy, hz, smul_lie, lie_smul, add_smul]
      | zero => simp
      | add u v _ _ hu hv => simp only [lie_add, map_add, hu, hv]; abel
    | zero => simp
    | add u v _ _ hu hv => simp only [add_lie, map_add, hu, hv]; abel
  refine ⟨hSL, fun y z => ?_⟩
  have en : N = D - S := by rw [e]; abel
  rw [en]
  simp only [LinearMap.sub_apply, h y z, hSL y z, lie_sub, sub_lie]
  abel
end Generalised

variable [FiniteDimensional ℂ L]

lemma ad_zero (hL : NoSolvable L) {z : L} (hz : ad ℂ L z = 0) : z = 0 := by
  apply (nondeg hL).1
  intro y
  rw [killingForm_apply_apply, hz, LinearMap.zero_comp, map_zero]

lemma ad_inj (hL : NoSolvable L) {z z' : L} (h : ad ℂ L z = ad ℂ L z') : z = z' :=
  sub_eq_zero.mp (ad_zero hL (by rw [map_sub, h, sub_self]))

/-- Step 1: every derivation is inner. -/
theorem inner (hL : NoSolvable L) {D : End ℂ L} (h : Leibniz D) : ∃! z, D = ad ℂ L z := by
  let t : Dual ℂ L := (LinearMap.trace ℂ L) ∘ₗ (LinearMap.mulLeft ℂ D) ∘ₗ (ad ℂ L).toLinearMap
  let z := (LinearMap.BilinForm.toDual (killingForm ℂ L) (nondeg hL)).symm t
  have hz (y : L) : LinearMap.trace ℂ L (D * ad ℂ L y) = killingForm ℂ L z y :=
    (LinearMap.BilinForm.apply_toDual_symm_apply (B := killingForm ℂ L) (hB := nondeg hL) t y).symm
  let D' := D - ad ℂ L z
  have lD : Leibniz D' := fun x y => by
    simp only [D', LinearMap.sub_apply, h x y, leibniz_ad z x y, lie_sub, sub_lie]
    abel
  have tr (y : L) : LinearMap.trace ℂ L (D' * ad ℂ L y) = 0 := by
    rw [sub_mul, map_sub, hz, killingForm_apply_apply]
    exact sub_self _
  have zero (x : L) : D' x = 0 := by
    apply (nondeg hL).1
    intro y
    rw [killingForm_apply_apply, ← bracket lD x]
    calc LinearMap.trace ℂ L ((D' * ad ℂ L x - ad ℂ L x * D') * ad ℂ L y)
        = LinearMap.trace ℂ L (D' * (ad ℂ L x * ad ℂ L y - ad ℂ L y * ad ℂ L x)) := by
          have cyc := LinearMap.trace_mul_comm ℂ (ad ℂ L x) (D' * ad ℂ L y)
          rw [mul_assoc] at cyc
          rw [sub_mul (D' * ad ℂ L x), mul_sub D', map_sub, map_sub, mul_assoc, mul_assoc, cyc]
      _ = LinearMap.trace ℂ L (D' * ad ℂ L ⁅x, y⁆) := by rw [LieHom.map_lie, Ring.lie_def]
      _ = 0 := tr _
  have e : D = ad ℂ L z := sub_eq_zero.mp (LinearMap.ext zero)
  exact ⟨z, e, fun z' hz' => ad_inj hL (hz'.symm.trans e)⟩

/-- ring.lie-structure.jordan.proof. Derivations are inner, and every element has a semisimple
and a nilpotent part, given by polynomials without constant term. -/
theorem jordan (hL : NoSolvable L) :
    (∀ D : End ℂ L, (∀ x y, D ⁅x, y⁆ = ⁅D x, y⁆ + ⁅x, D y⁆) → ∃! z, D = ad ℂ L z) ∧
    ∀ x : L, ∃ s n : L, (Semi s ∧ Nil n ∧ x = s + n ∧ ⁅s, n⁆ = 0) ∧
      (∀ s' n' : L, Semi s' → Nil n' → x = s' + n' → ⁅s', n'⁆ = 0 → s' = s ∧ n' = n) ∧
      (∃ P Q : ℂ[X], P.coeff 0 = 0 ∧ Q.coeff 0 = 0 ∧
        ad ℂ L s = aeval (ad ℂ L x) P ∧ ad ℂ L n = aeval (ad ℂ L x) Q) ∧
      ∀ y : L, ⁅x, y⁆ = 0 → ⁅s, y⁆ = 0 ∧ ⁅n, y⁆ = 0 := by
  refine ⟨fun D h => inner hL h, fun x => ?_⟩
  -- Step 3
  obtain ⟨S, N, P, Q, hS, hN, e, c, hP, hQ, eP, eQ⟩ := parts (ad ℂ L x)
  obtain ⟨lS, lN⟩ := parts_leibniz (leibniz_ad x) e hS hN c
  obtain ⟨s, rfl, -⟩ := inner hL lS
  obtain ⟨n, rfl, -⟩ := inner hL lN
  have kill (R : ℂ[X]) (hR : R.coeff 0 = 0) (y : L) (hy : ⁅x, y⁆ = 0) :
      aeval (ad ℂ L x) R y = 0 := by
    obtain ⟨R', rfl⟩ := X_dvd_iff.mpr hR
    rw [mul_comm, map_mul, aeval_X, mul_apply_eq_comp, ad_apply, hy, map_zero]
  refine ⟨s, n, ⟨hS, hN, ad_inj hL (by rw [map_add]; exact e), ?_⟩, ?_, ⟨P, Q, hP, hQ, eP, eQ⟩, ?_⟩
  · apply ad_zero hL
    rw [LieHom.map_lie, Ring.lie_def, c.eq, sub_self]
  · intro s' n' hs' hn' e' c'
    have cc : Commute (ad ℂ L s') (ad ℂ L n') := by
      rw [commute_iff_lie_eq, ← LieHom.map_lie, c', map_zero]
    obtain ⟨h1, h2⟩ := parts_unique (by rw [← e, ← map_add, ← e']) hs' hn' cc hS hN c
    exact ⟨ad_inj hL h1, ad_inj hL h2⟩
  · intro y hy
    constructor
    · rw [← ad_apply ℂ, eP]; exact kill P hP y hy
    · rw [← ad_apply ℂ, eQ]; exact kill Q hQ y hy

end Arche.Lessons.LieStructure.Jordan
