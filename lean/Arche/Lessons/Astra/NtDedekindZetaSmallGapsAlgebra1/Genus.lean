import Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra1.Shared
import Arche.Lessons.GenusTheory.Classes

/-! Step 4. Factor an order-two character through the genus signs and evaluate the
resulting character of the sign group on residue classes prime to the discriminant. -/

noncomputable section
namespace Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra1.Genus

open Set Metric Filter Topology
open NumberField Module Ideal IsDedekindDomain
open Arche.Lessons.DedekindZeta
open Arche.Lessons.GenusTheory.Shared Arche.Lessons.GenusTheory.SharedSigns
open Arche.Lessons.GenusTheory.Classes
open scoped Classical nonZeroDivisors ComplexConjugate
set_option maxHeartbeats 800000


section General

variable {G : Type*} [CommGroup G] {ι : Type*} [Fintype ι]

lemma square_sign (s : ℤˣ) : s * s = 1 := by
  rcases Int.units_eq_one_or s with h | h <;> rw [h] <;> decide

omit [Fintype ι] in
lemma signs_sq (s : ι → ℤˣ) : s * s = 1 := funext fun i => square_sign (s i)

/-- The extension is a product of the coordinates on which it is nontrivial. -/
lemma coordinates (η : (ι → ℤˣ) →* ℂˣ) :
    ∃ U : Finset ι, ∀ s : ι → ℤˣ, (η s : ℂ) = ∏ i ∈ U, ((s i : ℤ) : ℂ) := by
  let e (i : ι) (u : ℤˣ) : ι → ℤˣ := Pi.mulSingle i u
  let f (i : ι) := (η (e i (-1)) : ℂ)
  have he (i : ι) : f i = 1 ∨ f i = -1 := by
    apply sq_eq_one_iff.mp
    unfold f
    rw [sq, ← Units.val_mul, ← map_mul, signs_sq, map_one, Units.val_one]
  refine ⟨Finset.univ.filter fun i => f i ≠ 1, fun s => ?_⟩
  have hp : (∏ i, e i (s i)) = s := Finset.univ_prod_mulSingle s
  calc (η s : ℂ) = (η (∏ i, e i (s i)) : ℂ) := by rw [hp]
       _ = _ := by
         rw [map_prod, Finset.prod_filter]
         change Units.coeHom ℂ (∏ i, η (e i (s i))) = _
         rw [map_prod]
         simp only [Units.coeHom_apply]
         refine Finset.prod_congr rfl fun i _ => ?_
         rcases Int.units_eq_one_or (s i) with h | h
         · simp [h, e]
         · rw [h]
           change f i = _
           rcases he i with hh | hh <;> simp [hh]

lemma through_signs (F : G →* (ι → ℤˣ)) (hF : ∀ a, F a = 1 ↔ IsSquare a)
    (ρ : G →* ℂˣ) (hr : ρ⁻¹ = ρ) :
    ∃ η : (ι → ℤˣ) →* ℂˣ, ∀ a, η (F a) = ρ a := by
  have hk : F.rangeRestrict.ker ≤ ρ.ker := by
    intro a ha
    have e : F a = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp ha)
    obtain ⟨b, rfl⟩ := (hF a).mp e
    have eq : (ρ b)⁻¹ = ρ b := DFunLike.congr_fun hr b
    rw [MonoidHom.mem_ker, map_mul]
    simpa only [eq] using inv_mul_cancel (ρ b)
  let g := F.rangeRestrict.liftOfSurjective F.rangeRestrict_surjective ⟨ρ, hk⟩
  obtain ⟨η, hη⟩ := MonoidHom.domRestrict_surjective ℂ F.range g
  refine ⟨η, fun a => ?_⟩
  change MonoidHom.domRestrictHom F.range ℂˣ η (F.rangeRestrict a) = _
  rw [hη]
  exact MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _

end General

variable {d k : ℤ} [hd : Disc d k]

local notation "D" => (d ^ 2 - 4 * k)
local notation "m" => Int.natAbs (d ^ 2 - 4 * k)

omit hd in
lemma cop_iff {n : ℕ} : IsCoprime (n : ℤ) D ↔ n.Coprime m := by
  simp [Int.isCoprime_iff_nat_coprime]

omit hd in
lemma modeq {a b : ℤ} (hab : (a : ZMod m) = (b : ZMod m)) : a ≡ b [ZMOD D] :=
  Int.modEq_natAbs.mp ((ZMod.intCast_eq_intCast_iff a b m).mp hab)

local instance modulus : NeZero m := ⟨by have := hd.neg; omega⟩

/-- Each Hilbert sign is a homomorphism on the units modulo |D|. -/
def signs : (ZMod m)ˣ →* (T d k → ℤˣ) := MonoidHom.mk'
    (fun u p => eps D p ((u : ZMod m).val : ℤ)) fun u v => by
  funext p
  have hu := (cop_iff (d := d) (k := k)).mpr (ZMod.val_coe_unit_coprime u)
  have hv := (cop_iff (d := d) (k := k)).mpr (ZMod.val_coe_unit_coprime v)
  rw [Pi.mul_apply, ← eps_mul' hu hv]
  exact eps_congr (cop_iff.mpr (ZMod.val_coe_unit_coprime (u * v)))
    (modeq (by simp)) p

lemma signs_eq (n : ℕ) (hn : n.Coprime m) (p : T d k) :
    signs (ZMod.unitOfCoprime n hn) p = eps D p n := by
  let u := ZMod.unitOfCoprime n hn
  exact eps_congr (cop_iff.mpr (ZMod.val_coe_unit_coprime u)) (modeq (by rw [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_natCast]; rfl)) p

/-- The norm of I is represented by the form of its conjugate ideal. -/
lemma represented (I : (Ideal (R d k))⁰) (hc : (absNorm I.val).Coprime m) :
    (absNorm I.val : ℤ) ∈ W (ClassGroup.mk0 I)⁻¹ := by
  have he := mul_conj (nonZeroDivisors.coe_ne_zero I)
  have hJ : Arche.Lessons.GenusTheory.Classes.conj I.val ≠ ⊥ := by
    rw [Ne, ← absNorm_eq_zero_iff, absNorm_conj, absNorm_eq_zero_iff]
    exact nonZeroDivisors.coe_ne_zero I
  let J : (Ideal (R d k))⁰ := ⟨Arche.Lessons.GenusTheory.Classes.conj I.val, mem_nonZeroDivisors_of_ne_zero hJ⟩
  have hp : ClassGroup.mk0 J = (ClassGroup.mk0 I)⁻¹ := eq_inv_of_mul_eq_one_right
    (mk0_principal (I := I) (J := J) he)
  rw [← hp, W_iff]
  have hN : absNorm J.val = absNorm I.val := absNorm_conj _
  refine ⟨by exact_mod_cast absNorm_pos_of_nonZeroDivisors I, cop_iff.mpr hc, ((absNorm J.val : ℤ) : R d k),
    absNorm_mem' _, ?_⟩
  rw [nm_int, hN, sq]


lemma coprime_ideal (c : ClassGroup (R d k)) :
    ∃ J : (Ideal (R d k))⁰, ClassGroup.mk0 J = c ∧ (absNorm J.val).Coprime m := by
  obtain ⟨n, hn, _⟩ := W_values c⁻¹ 1 le_rfl
  obtain ⟨J, hJ, hN⟩ := as_norm hn
  rw [inv_inv] at hJ
  exact ⟨J, hJ, cop_iff.mp (by rw [hN]; exact hn.2.1)⟩

/-- The extension is a product of local signs. Using its restriction to the residue
units defines a Dirichlet character, including its zero values at nonunits. -/
theorem induce (ρ : ClassGroup (R d k) →* ℂˣ) (hr : ρ⁻¹ = ρ) :
    ∃ ψ : DirichletCharacter ℂ m, (∀ n : ℕ, n.Coprime m → (ψ n)^2 = 1) ∧
      (∀ I : (Ideal (R d k))⁰, (absNorm I.val).Coprime m →
        ψ (absNorm I.val) = (ρ (ClassGroup.mk0 I) : ℂ)) ∧
      ∃ U : Finset (T d k), ∀ n : ℕ, n.Coprime m → ψ n = ∏ p ∈ U, ((eps D p n : ℤ) : ℂ) := by
  obtain ⟨η, hη⟩ := through_signs chi kernel ρ hr
  let ψ : DirichletCharacter ℂ m := MulChar.ofUnitHom (η.comp signs)
  have he (n : ℕ) (hn : n.Coprime m) :
      ψ n = (η (signs (ZMod.unitOfCoprime n hn)) : ℂ) := by
    change MulChar.ofUnitHom (η.comp signs) (↑(ZMod.unitOfCoprime n hn) : ZMod m) = _
    rw [MulChar.ofUnitHom_coe]; rfl
  refine ⟨ψ, fun n hn => ?_, fun I hi => ?_, ?_⟩
  · rw [he n hn, sq, ← Units.val_mul, ← map_mul, signs_sq, map_one, Units.val_one]
  · have key : signs (ZMod.unitOfCoprime (absNorm I.val) hi) = chi (ClassGroup.mk0 I) := by
      funext p
      rw [signs_eq, chi_eq (represented I hi), map_inv, Pi.inv_apply]
      exact inv_eq_of_mul_eq_one_right (square_sign _)
    rw [he _ hi, key, hη]
  · obtain ⟨U, hu⟩ := coordinates η
    refine ⟨U, fun n hn => ?_⟩
    rw [he n hn, hu]
    simp_rw [signs_eq]

end Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra1.Genus
