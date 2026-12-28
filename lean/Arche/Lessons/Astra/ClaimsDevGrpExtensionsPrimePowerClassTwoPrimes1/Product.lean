import Arche.Lessons.Astra.ClaimsDevGrpExtensionsPrimePowerClassTwoPrimes1.Upper

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsDevGrpExtensionsPrimePowerClassTwoPrimes1.Product
open Finset Polynomial IsCyclotomicExtension IntermediateField
variable {n d : ℕ} [NeZero n] [NeZero d]

private def rep (u : (ZMod n)ˣ) : ℕ :=
  if (u : ZMod n).val = 0 then n else (u : ZMod n).val

private lemma residues (f : ℕ → ℂ) (h : f 0 = f n) :
    (∏ u : (ZMod n)ˣ, f (u : ZMod n).val) =
    ∏ k ∈ (Icc 1 n).filter (fun k => k.Coprime n), f k := by
  have cast (u : (ZMod n)ˣ) : (rep u : ZMod n) = u := by
    unfold rep
    split
    · rename_i e
      rw [ZMod.natCast_self]
      simpa only [e, Nat.cast_zero] using ZMod.natCast_zmod_val (u : ZMod n)
    · exact ZMod.natCast_zmod_val _
  refine prod_bij (fun u _ => rep u) ?_ ?_ ?_ ?_
  · intro u _
    have c := ZMod.val_coe_unit_coprime u
    have l := ZMod.val_lt (u : ZMod n)
    simp only [mem_filter, mem_Icc, rep]
    split
    · rename_i e
      rw [e] at c
      have : n = 1 := by simpa using c
      simp [this]
    · exact ⟨by omega, c⟩
  · intro u _ v _ e
    exact Units.ext ((cast u).symm.trans ((congrArg Nat.cast e).trans (cast v)))
  · intro k hk
    obtain ⟨hk, c⟩ := mem_filter.mp hk
    obtain ⟨lo, hi⟩ := mem_Icc.mp hk
    refine ⟨ZMod.unitOfCoprime k c, mem_univ _, ?_⟩
    change (if (k : ZMod n).val = 0 then n else (k : ZMod n).val) = k
    rw [ZMod.val_natCast]
    rcases hi.eq_or_lt with rfl | lt
    · simp
    · rw [Nat.mod_eq_of_lt lt, ite_eq_right (by omega)]
  · intro u _
    unfold rep
    split
    · rename_i e
      rw [e, h]
    · rfl

set_option maxHeartbeats 800000 in
theorem certificate (z : Fin d → ℂ) (hz : ∀ i, z i ^ n = 1) (hne : (∑ i, z i) / (d : ℂ) ≠ 0) :
    (IsIntegral ℤ ((∑ i, z i) / (d : ℂ)) →
      1 ≤ ∏ k ∈ (Icc 1 n).filter (fun k => k.Coprime n), ‖(∑ i, z i ^ k) / (d : ℂ)‖) ∧
    ((∃ i j, z i ≠ z j) →
      (∏ k ∈ (Icc 1 n).filter (fun k => k.Coprime n), ‖(∑ i, z i ^ k) / (d : ℂ)‖) < 1) := by
  classical
  refine ⟨fun hi => ?_, Upper.upper z hz⟩
  let ξ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hp : IsPrimitiveRoot ξ n := Complex.isPrimitiveRoot_exp n (NeZero.ne _)
  let K := ℚ⟮ξ⟯
  have : IsCyclotomicExtension {n} ℚ K := hp.intermediateField_adjoin_isCyclotomicExtension ℚ
  have : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {n} ℚ K
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {n} ℚ K
  have mem (i) : z i ∈ K := by
    obtain ⟨m, -, hm⟩ := hp.eq_pow_of_pow_eq_one (hz i)
    rw [← hm]
    exact K.pow_mem (mem_adjoin_simple_self ℚ ξ) m
  let w (i) : K := ⟨z i, mem i⟩
  have hw (i) : w i ^ n = 1 := K.val.injective (by rw [map_pow, map_one]; exact hz i)
  let x : K := (∑ i, w i) / (d : K)
  have hx : K.val x = (∑ i, z i) / (d : ℂ) := by simp [x, w]
  rw [← hx] at hi hne
  have ix : IsIntegral ℤ x := (isIntegral_algebraMap_iff (B := ℂ)).mp hi
  have nx : x ≠ 0 := fun e => hne (by rw [e, map_zero])
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ ix)
  have mn : m ≠ 0 := fun e => (Algebra.norm_ne_zero_iff.mpr nx : Algebra.norm ℚ x ≠ 0)
    (by rw [← hm, e, map_zero])
  let f (k : ℕ) := (∑ i, z i ^ k) / (d : ℂ)
  have hf : f 0 = f n := by simp [f, hz]
  have irr := cyclotomic.irreducible_rat (NeZero.pos n)
  have eq : (m : ℂ) = ∏ k ∈ (Icc 1 n).filter (fun k => k.Coprime n), f k := by
    rw [← residues f hf]
    calc
      (m : ℂ) = K.val (algebraMap ℚ K (Algebra.norm ℚ x)) := by rw [← hm]; simp
      _ = ∏ σ : Gal(K/ℚ), K.val (σ x) := by rw [Algebra.norm_eq_prod_automorphisms, map_prod]
      _ = _ := by
        apply Fintype.prod_equiv (autEquivPow K irr).toEquiv
        intro σ
        simp only [x, map_div₀, map_sum, map_natCast, f]
        simp_rw [fun i => autEquivPow_apply_of_pow_eq_one K irr σ (hw i), map_pow]
        rfl
  change 1 ≤ ∏ k ∈ (Icc 1 n).filter (fun k => k.Coprime n), ‖f k‖
  rw [← norm_prod, ← eq, Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs mn

end Arche.Lessons.Astra.ClaimsDevGrpExtensionsPrimePowerClassTwoPrimes1.Product
