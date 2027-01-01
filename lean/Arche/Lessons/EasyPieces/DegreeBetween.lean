import Mathlib

/-! Certificate of `fld.galois.kummer/degree-between`. Written by DeepSeek V4.1 Flash, read against the text by two Opus 5.6 readers. -/

open Polynomial
open scoped IntermediateField

namespace Arche.Lessons.EasyPieces.DegreeBetween

set_option maxHeartbeats 800000

theorem main
    (K L : Type*) [Field K] [Field L] [Algebra K L]
    (ζ : K) (hζ : IsPrimitiveRoot ζ 12)
    (a : L) (ha : ∃ c : K, a ^ 12 = algebraMap K L c)
    (hgen : IntermediateField.adjoin K {a} = ⊤)
    (hdeg : Module.finrank K L = 12) :
    (Module.finrank K (IntermediateField.adjoin K {a ^ 3}) = 4) ∧
    (Module.finrank K (IntermediateField.adjoin K {a ^ 4}) = 3) ∧
    (Module.finrank K (IntermediateField.adjoin K {a ^ 2}) = 6) ∧
    (Module.finrank K (IntermediateField.adjoin K {a + a ^ 3}) = 12) ∧
    ((a ^ 3) ^ 4 ∈ Set.range (algebraMap K L)) ∧
    ((a ^ 4) ^ 3 ∈ Set.range (algebraMap K L)) ∧
    ((a ^ 2) ^ 6 ∈ Set.range (algebraMap K L)) ∧
    (Nat.card (Set.range (fun τ : Gal(L/K) => τ (a ^ 3))) = 4) ∧
    (Nat.card (Set.range (fun τ : Gal(L/K) => τ (a ^ 4))) = 3) ∧
    (Nat.card (Set.range (fun τ : Gal(L/K) => τ (a ^ 2))) = 6) ∧
    (Nat.card (Set.range (fun τ : Gal(L/K) => τ (a + a ^ 3))) = 12) := by
  classical
  obtain ⟨c, hc⟩ := ha
  haveI : FiniteDimensional K L := by
    apply FiniteDimensional.of_finrank_eq_succ (n := 11)
    rw [hdeg]
  have hint_a : IsIntegral K a := by
    refine ⟨X ^ 12 - C c, monic_X_pow_sub_C c (by norm_num), ?_⟩
    simp [hc]
  have hmin_a : (minpoly K a).natDegree = 12 := by
    rw [← IntermediateField.adjoin.finrank hint_a]
    rw [hgen, IntermediateField.finrank_top']
    exact hdeg
  have ha0 : a ≠ 0 := by
    intro h0
    have hrange : a ∈ Set.range (algebraMap K L) := by
      rw [h0]
      exact ⟨0, by simp⟩
    have h1 : (minpoly K a).natDegree = 1 :=
      (minpoly.natDegree_eq_one_iff).2 hrange
    omega
  have hK : (primitiveRoots (Module.finrank K L) K).Nonempty := by
    refine ⟨ζ, ?_⟩
    rw [hdeg, mem_primitiveRoots (by norm_num)]
    exact hζ
  have hc_fin : a ^ (Module.finrank K L) = algebraMap K L c := by
    simpa [hdeg] using hc
  have H : Irreducible (X ^ Module.finrank K L - C c) :=
    irreducible_X_pow_sub_C_of_root_adjoin_eq_top hc_fin hgen
  have H12 : Irreducible (X ^ 12 - C c : K[X]) := by
    simpa [hdeg] using H
  haveI : IsSplittingField K L (X ^ Module.finrank K L - C c) :=
    isSplittingField_X_pow_sub_C_of_root_adjoin_eq_top hK hc_fin hgen
  haveI : IsSplittingField K L (X ^ 12 - C c : K[X]) := by
    simpa [hdeg] using (inferInstance : IsSplittingField K L (X ^ Module.finrank K L - C c))
  let Φ : Gal(L/K) ≃* Multiplicative (ZMod 12) :=
    autEquivZmod (n := 12) (a := c) (L := L) H12 hζ
  let σ (i : ZMod 12) : Gal(L/K) := Φ.symm (Multiplicative.ofAdd i)
  have hσ_a_nat (m : ℕ) : σ (m : ZMod 12) a = ζ ^ m • a := by
    exact autEquivZmod_symm_apply_natCast (n := 12) (a := c) (α := a) H12 L hc hζ m
  have hσ_pow (i d : ℕ) :
      σ (i : ZMod 12) (a ^ d) = ζ ^ (i * d) • (a ^ d) := by
    rw [map_pow, hσ_a_nat i]
    simp [Algebra.smul_def, mul_pow, pow_mul, mul_comm]
  have degree_power (d m : ℕ) (hdpos : 0 < d) (hm : 12 / d = m) (hdm : d * m = 12)
      (hmpos : 0 < m) :
      Module.finrank K (IntermediateField.adjoin K {a ^ d}) = m := by
    let x : L := a ^ d
    have hxpow : x ^ m = algebraMap K L c := by
      dsimp [x]
      rw [← pow_mul, hdm, hc]
    have hint_x : IsIntegral K x := by
      refine ⟨X ^ m - C c, monic_X_pow_sub_C c hmpos.ne', ?_⟩
      simp [hxpow]
    have hle : (minpoly K x).natDegree ≤ m := by
      have hdvd : minpoly K x ∣ (X ^ m - C c : K[X]) := by
        rw [minpoly.dvd_iff]
        simp [hxpow]
      calc (minpoly K x).natDegree
          ≤ (X ^ m - C c : K[X]).natDegree :=
            natDegree_le_of_dvd hdvd (monic_X_pow_sub_C c hmpos.ne').ne_zero
        _ = m := natDegree_X_pow_sub_C c
    have hprim : IsPrimitiveRoot (ζ ^ d) m := by
      have h' := hζ.pow_of_dvd hdpos.ne' ⟨m, hdm.symm⟩
      simpa [hm] using h'
    have hdist (i j : ℕ) (hi : i < m) (hj : j < m)
        (heq : σ (i : ZMod 12) x = σ (j : ZMod 12) x) : i = j := by
      dsimp [x] at heq
      rw [hσ_pow i d, hσ_pow j d] at heq
      have heq' : algebraMap K L (ζ ^ (i * d)) * a ^ d =
          algebraMap K L (ζ ^ (j * d)) * a ^ d := by
        simpa [Algebra.smul_def] using heq
      have hcancel : ζ ^ (i * d) = ζ ^ (j * d) := by
        apply (algebraMap K L).injective
        exact mul_right_cancel₀ (pow_ne_zero d ha0) heq'
      have hpow : (ζ ^ d) ^ i = (ζ ^ d) ^ j := by
        simpa [pow_mul, mul_comm] using hcancel
      exact hprim.pow_inj hi hj hpow
    let S : Finset L := Finset.univ.image (fun i : Fin m => σ (i.val : ZMod 12) x)
    have hinj : Function.Injective (fun i : Fin m => σ (i.val : ZMod 12) x) := by
      intro i j hij
      exact Fin.ext (hdist i.val j.val i.isLt j.isLt hij)
    have hScard : S.card = m := by
      dsimp [S]
      rw [Finset.card_image_of_injective]
      · simp
      · exact hinj
    have hmap_ne_zero : (minpoly K x).map (algebraMap K L) ≠ 0 := by
      exact (Polynomial.map_ne_zero_iff (algebraMap K L).injective).2 (minpoly.ne_zero hint_x)
    have hsub : S.val ⊆ ((minpoly K x).map (algebraMap K L)).roots := by
      intro y hy
      have hyS : y ∈ S := by simpa using hy
      rw [Finset.mem_image] at hyS
      obtain ⟨i, -, rfl⟩ := hyS
      rw [Polynomial.mem_roots hmap_ne_zero, Polynomial.IsRoot.def]
      rw [Polynomial.eval_map]
      change Polynomial.aeval (σ (i.val : ZMod 12) x) (minpoly K x) = 0
      rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
    have hge : m ≤ (minpoly K x).natDegree := by
      have hcardle : S.card ≤ ((minpoly K x).map (algebraMap K L)).natDegree :=
        Polynomial.card_le_degree_of_subset_roots hsub
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective] at hcardle
      simpa [hScard] using hcardle
    have hmin : (minpoly K x).natDegree = m := le_antisymm hle hge
    change Module.finrank K (K⟮x⟯) = m
    rw [IntermediateField.adjoin.finrank hint_x, hmin]
  have orbit_power (d m : ℕ) (hdpos : 0 < d) (hm : 12 / d = m) (hdm : d * m = 12)
      (hmpos : 0 < m) :
      Nat.card (Set.range (fun τ : Gal(L/K) => τ (a ^ d))) = m := by
    let x : L := a ^ d
    have hprim : IsPrimitiveRoot (ζ ^ d) m := by
      have h' := hζ.pow_of_dvd hdpos.ne' ⟨m, hdm.symm⟩
      simpa [hm] using h'
    have hdist (i j : ℕ) (hi : i < m) (hj : j < m)
        (heq : σ (i : ZMod 12) x = σ (j : ZMod 12) x) : i = j := by
      dsimp [x] at heq
      rw [hσ_pow i d, hσ_pow j d] at heq
      have heq' : algebraMap K L (ζ ^ (i * d)) * a ^ d =
          algebraMap K L (ζ ^ (j * d)) * a ^ d := by
        simpa [Algebra.smul_def] using heq
      have hcancel : ζ ^ (i * d) = ζ ^ (j * d) := by
        apply (algebraMap K L).injective
        exact mul_right_cancel₀ (pow_ne_zero d ha0) heq'
      have hpow : (ζ ^ d) ^ i = (ζ ^ d) ^ j := by
        simpa [pow_mul, mul_comm] using hcancel
      exact hprim.pow_inj hi hj hpow
    let S : Finset L := Finset.univ.image (fun i : Fin m => σ (i.val : ZMod 12) x)
    have hinj : Function.Injective (fun i : Fin m => σ (i.val : ZMod 12) x) := by
      intro i j hij
      exact Fin.ext (hdist i.val j.val i.isLt j.isLt hij)
    have hScard : S.card = m := by
      dsimp [S]
      rw [Finset.card_image_of_injective]
      · simp
      · exact hinj
    have hset : Set.range (fun τ : Gal(L/K) => τ x) = (S : Set L) := by
      ext y
      constructor
      · rintro ⟨τ, rfl⟩
        change τ x ∈ (S : Set L)
        let i : ZMod 12 := Multiplicative.toAdd (Φ τ)
        let n : ℕ := i.val
        let r : ℕ := n % m
        have hΦeq : Multiplicative.ofAdd i = Φ τ := by
          dsimp [i]
        have hτeq : τ = σ i := by
          dsimp [σ]
          rw [hΦeq]
          exact (Φ.symm_apply_apply τ).symm
        have hni : (n : ZMod 12) = i := by
          dsimp [n]
          simp
        have hrmem : r < m := Nat.mod_lt n hmpos
        have hpowred : ζ ^ (n * d) = ζ ^ (r * d) := by
          have h := pow_mod_orderOf (ζ ^ d) n
          rw [← hprim.eq_orderOf] at h
          dsimp [r]
          have h' : (ζ ^ d) ^ n = (ζ ^ d) ^ (n % m) := h.symm
          simpa [← pow_mul, mul_comm] using h'
        have hτn : τ = σ (n : ZMod 12) := by
          rw [hτeq]
          exact congrArg σ hni.symm
        have himage : τ x = σ (r : ZMod 12) x := by
          calc τ x = σ (n : ZMod 12) x := by rw [hτn]
            _ = ζ ^ (n * d) • a ^ d := hσ_pow n d
            _ = ζ ^ (r * d) • a ^ d := by rw [hpowred]
            _ = σ (r : ZMod 12) x := (hσ_pow r d).symm
        rw [himage]
        rw [Finset.mem_coe, Finset.mem_image]
        exact ⟨⟨r, hrmem⟩, Finset.mem_univ _, rfl⟩
      · intro hy
        rw [Finset.mem_coe] at hy
        rw [Finset.mem_image] at hy
        obtain ⟨i, -, rfl⟩ := hy
        exact ⟨σ (i.val : ZMod 12), rfl⟩
    rw [hset]
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
    exact hScard
  have h2 : Module.finrank K (IntermediateField.adjoin K {a ^ 2}) = 6 :=
    degree_power 2 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Module.finrank K (IntermediateField.adjoin K {a ^ 3}) = 4 :=
    degree_power 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : Module.finrank K (IntermediateField.adjoin K {a ^ 4}) = 3 :=
    degree_power 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have o2 : Nat.card (Set.range (fun τ : Gal(L/K) => τ (a ^ 2))) = 6 :=
    orbit_power 2 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have o3 : Nat.card (Set.range (fun τ : Gal(L/K) => τ (a ^ 3))) = 4 :=
    orbit_power 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have o4 : Nat.card (Set.range (fun τ : Gal(L/K) => τ (a ^ 4))) = 3 :=
    orbit_power 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let b : L := a + a ^ 3
  have hσ_b (i : ℕ) : σ (i : ZMod 12) b = ζ ^ i • a + ζ ^ (3 * i) • a ^ 3 := by
    dsimp [b]
    rw [map_add, hσ_a_nat i, hσ_pow i 3]
    simp [mul_comm]
  have hdist_b (i j : ℕ) (hi : i < 12) (hj : j < 12)
      (heq : σ (i : ZMod 12) b = σ (j : ZMod 12) b) : i = j := by
    rw [hσ_b i, hσ_b j] at heq
    have heqL : algebraMap K L (ζ ^ i) * a + algebraMap K L (ζ ^ (3 * i)) * a ^ 3 =
        algebraMap K L (ζ ^ j) * a + algebraMap K L (ζ ^ (3 * j)) * a ^ 3 := by
      simpa [Algebra.smul_def] using heq
    by_cases hζij : ζ ^ i = ζ ^ j
    · exact hζ.pow_inj hi hj hζij
    · have hζi3j3 : ζ ^ (3 * i) ≠ ζ ^ (3 * j) := by
        intro hcube
        have hmapcube : algebraMap K L (ζ ^ (3 * i)) =
            algebraMap K L (ζ ^ (3 * j)) := by rw [hcube]
        have hEqA : (algebraMap K L (ζ ^ i) - algebraMap K L (ζ ^ j)) * a = 0 := by
          linear_combination heqL - (a ^ 3) * hmapcube
        have hsubzero : algebraMap K L (ζ ^ i) - algebraMap K L (ζ ^ j) = 0 :=
          (mul_eq_zero.mp hEqA).resolve_right ha0
        have hmapij : algebraMap K L (ζ ^ i) = algebraMap K L (ζ ^ j) := sub_eq_zero.mp hsubzero
        exact hζij ((algebraMap K L).injective hmapij)
      have hdenK : ζ ^ (3 * i) - ζ ^ (3 * j) ≠ 0 := sub_ne_zero.mpr hζi3j3
      have hcancel_eq : algebraMap K L (ζ ^ i - ζ ^ j) +
          a ^ 2 * algebraMap K L (ζ ^ (3 * i) - ζ ^ (3 * j)) = 0 := by
        have hafactor : a * (algebraMap K L (ζ ^ i - ζ ^ j) +
            a ^ 2 * algebraMap K L (ζ ^ (3 * i) - ζ ^ (3 * j))) = 0 := by
          rw [map_sub, map_sub]
          linear_combination heqL
        exact (mul_eq_zero.mp hafactor).resolve_left ha0
      have ha2range : a ^ 2 ∈ Set.range (algebraMap K L) := by
        refine ⟨- (ζ ^ i - ζ ^ j) / (ζ ^ (3 * i) - ζ ^ (3 * j)), ?_⟩
        have hdenL : algebraMap K L (ζ ^ (3 * i) - ζ ^ (3 * j)) ≠ 0 :=
          (map_ne_zero_iff (algebraMap K L) (algebraMap K L).injective).2 hdenK
        have hcalc : a ^ 2 * algebraMap K L (ζ ^ (3 * i) - ζ ^ (3 * j)) =
            - algebraMap K L (ζ ^ i - ζ ^ j) := by
          linear_combination hcancel_eq
        rw [map_div₀, map_neg]
        symm
        rw [eq_div_iff hdenL]
        exact hcalc
      have hmem : a ^ 2 ∈ (⊥ : IntermediateField K L) := by
        rw [IntermediateField.mem_bot]
        exact ha2range
      have h2one : Module.finrank K K⟮a ^ 2⟯ = 1 :=
        IntermediateField.finrank_adjoin_simple_eq_one_iff.2 hmem
      omega
  have hint_b : IsIntegral K b := IsIntegral.of_finite K b
  have hle_b : (minpoly K b).natDegree ≤ 12 := by
    calc (minpoly K b).natDegree ≤ Module.finrank K L :=
          (minpoly.natDegree_le (A := K) (B := L) b)
      _ = 12 := hdeg
  let S : Finset L := Finset.univ.image (fun i : Fin 12 => σ (i.val : ZMod 12) b)
  have hinj : Function.Injective (fun i : Fin 12 => σ (i.val : ZMod 12) b) := by
    intro i j hij
    exact Fin.ext (hdist_b i.val j.val i.isLt j.isLt hij)
  have hScard : S.card = 12 := by
    dsimp [S]
    rw [Finset.card_image_of_injective]
    · simp
    · exact hinj
  have hset_b : Set.range (fun τ : Gal(L/K) => τ b) = (S : Set L) := by
    ext y
    constructor
    · rintro ⟨τ, rfl⟩
      change τ b ∈ (S : Set L)
      let i : ZMod 12 := Multiplicative.toAdd (Φ τ)
      have hΦeq : Multiplicative.ofAdd i = Φ τ := by
        dsimp [i]
      have hτeq : τ = σ i := by
        dsimp [σ]
        rw [hΦeq]
        exact (Φ.symm_apply_apply τ).symm
      have hni : (i.val : ZMod 12) = i := by simp
      have hτn : τ = σ (i.val : ZMod 12) := by
        rw [hτeq]
        exact congrArg σ hni.symm
      rw [hτn]
      rw [Finset.mem_coe, Finset.mem_image]
      exact ⟨⟨i.val, ZMod.val_lt i⟩, Finset.mem_univ _, rfl⟩
    · intro hy
      rw [Finset.mem_coe] at hy
      rw [Finset.mem_image] at hy
      obtain ⟨i, -, rfl⟩ := hy
      exact ⟨σ (i.val : ZMod 12), rfl⟩
  have ob : Nat.card (Set.range (fun τ : Gal(L/K) => τ b)) = 12 := by
    rw [hset_b, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    exact hScard
  have hmap_ne_zero : (minpoly K b).map (algebraMap K L) ≠ 0 := by
    exact (Polynomial.map_ne_zero_iff (algebraMap K L).injective).2 (minpoly.ne_zero hint_b)
  have hsub : S.val ⊆ ((minpoly K b).map (algebraMap K L)).roots := by
    intro y hy
    have hyS : y ∈ S := by simpa using hy
    rw [Finset.mem_image] at hyS
    obtain ⟨i, -, rfl⟩ := hyS
    rw [Polynomial.mem_roots hmap_ne_zero, Polynomial.IsRoot.def]
    rw [Polynomial.eval_map]
    change Polynomial.aeval (σ (i.val : ZMod 12) b) (minpoly K b) = 0
    rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  have hge_b : 12 ≤ (minpoly K b).natDegree := by
    have hcardle : S.card ≤ ((minpoly K b).map (algebraMap K L)).natDegree :=
      Polynomial.card_le_degree_of_subset_roots hsub
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective] at hcardle
    simpa [hScard] using hcardle
  have hmin_b : (minpoly K b).natDegree = 12 := le_antisymm hle_b hge_b
  have hb : Module.finrank K (IntermediateField.adjoin K {b}) = 12 := by
    rw [IntermediateField.adjoin.finrank hint_b, hmin_b]
  have ha12mem : a ^ 12 ∈ Set.range (algebraMap K L) := ⟨c, hc.symm⟩
  have hm3 : (a ^ 3) ^ 4 ∈ Set.range (algebraMap K L) := by
    rw [show (a ^ 3) ^ 4 = a ^ 12 by rw [← pow_mul]]
    exact ha12mem
  have hm4 : (a ^ 4) ^ 3 ∈ Set.range (algebraMap K L) := by
    rw [show (a ^ 4) ^ 3 = a ^ 12 by rw [← pow_mul]]
    exact ha12mem
  have hm2 : (a ^ 2) ^ 6 ∈ Set.range (algebraMap K L) := by
    rw [show (a ^ 2) ^ 6 = a ^ 12 by rw [← pow_mul]]
    exact ha12mem
  exact ⟨h3, h4, h2, by simpa [b] using hb, hm3, hm4, hm2, o3, o4, o2, by simpa [b] using ob⟩

end Arche.Lessons.EasyPieces.DegreeBetween