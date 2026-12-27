import Mathlib
import TauCeti.LinearAlgebra.Charpoly.Permutation

namespace Arche.Lessons.Astra.ClaimsDevLinCanonicalJordanOneTinyEntry1.Shuffle

open Polynomial Matrix Equiv

lemma multiplicities {d : ℕ} {z : ℂ} (hz : IsPrimitiveRoot z d)
    (s : Multiset ℕ) (hs : ∀ m ∈ s, 0 < m) :
    (s.map fun m => (X ^ m - 1 : ℂ[X])).prod ≠ 0 ∧
    rootMultiplicity z (s.map fun m => (X ^ m - 1 : ℂ[X])).prod =
      (s.filter fun m => d ∣ m).card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons m s ih =>
    have hm := hs m (by simp)
    have hp : (X ^ m - 1 : ℂ[X]) ≠ 0 := by simpa using X_pow_sub_C_ne_zero hm (1 : ℂ)
    have root : IsRoot (X ^ m - 1 : ℂ[X]) z ↔ d ∣ m := by
      simp [IsRoot, sub_eq_zero, hz.pow_eq_one_iff_dvd]
    obtain ⟨ne, eq⟩ := ih (fun i hi => hs i (by simp [hi]))
    rw [Multiset.map_cons, Multiset.prod_cons]
    refine ⟨mul_ne_zero hp ne, ?_⟩
    rw [rootMultiplicity_mul (mul_ne_zero hp ne), eq]
    by_cases hd : d ∣ m
    · have pos := (rootMultiplicity_pos hp).mpr (root.mpr hd)
      have bound := rootMultiplicity_le_one_of_separable
        (X_pow_sub_one_separable_iff.mpr (show (m : ℂ) ≠ 0 by exact_mod_cast hm.ne')) z
      rw [le_antisymm bound pos]
      simp [hd, add_comm]
    · rw [rootMultiplicity_eq_zero (mt root.mp hd)]
      simp [hd]

variable {α : Type*} [Fintype α] [DecidableEq α]

noncomputable abbrev P (σ : Perm α) := permMatrixHom (R := ℂ) σ

/-- If some length differs in count, take the largest such length.
All proper multiples have already been accounted for. -/
lemma recover (s t : Multiset ℕ) (hs : ∀ m ∈ s, 0 < m) (ht : ∀ m ∈ t, 0 < m)
    (same : ∀ d : ℕ, 0 < d →
      (s.filter fun m => d ∣ m).card = (t.filter fun m => d ∣ m).card) : s = t := by
  classical
  let bad := (s.toFinset ∪ t.toFinset).filter fun d => s.count d ≠ t.count d
  have mem {d : ℕ} (h : s.count d ≠ t.count d) : d ∈ bad := by
    refine Finset.mem_filter.mpr ⟨?_,h⟩
    simp only [Finset.mem_union,Multiset.mem_toFinset]
    by_contra! hn
    exact h ((Multiset.count_eq_zero_of_notMem hn.1).trans
      (Multiset.count_eq_zero_of_notMem hn.2).symm)
  by_contra ne
  have ex : bad.Nonempty := by
    by_contra no
    exact ne (Multiset.ext.mpr (fun d => by by_contra h; exact no ⟨d,mem h⟩))
  let d := bad.max' ex
  obtain ⟨hd,hdiff⟩ := Finset.mem_filter.mp (show d ∈ bad from bad.max'_mem ex)
  simp only [Finset.mem_union,Multiset.mem_toFinset] at hd
  have pos := hd.elim (hs d) (ht d)
  let part (u : Multiset ℕ) := u.filter fun m => d ∣ m
  have big : (part s).filter (fun m => ¬ d = m) = (part t).filter (fun m => ¬ d = m) := by
    apply Multiset.ext.mpr
    intro m
    simp only [part,Multiset.count_filter]
    by_cases h : s.count m = t.count m
    · rw [h]
    have le : m ≤ d := Finset.le_max' bad m (mem h)
    have hm := (Finset.mem_filter.mp (mem h)).1
    simp only [Finset.mem_union,Multiset.mem_toFinset] at hm
    have pm := hm.elim (hs m) (ht m)
    split_ifs with h₁ h₂
    · rfl
    · exact (h₁ (le_antisymm (Nat.le_of_dvd pm h₂) le)).elim
    · rfl
  have decomp (u : Multiset ℕ) :
      u.count d + ((part u).filter (fun m => ¬ d = m)).card = (part u).card := by
    have h := congrArg Multiset.card (Multiset.filter_add_not (Eq d) (part u))
    rw [Multiset.card_add, ← Multiset.count_eq_card_filter_eq] at h
    simpa only [part, Multiset.count_filter_of_pos (dvd_refl d)] using h
  have h := decomp s
  rw [big,show (part s).card = (part t).card from same d pos] at h
  exact hdiff (Nat.add_right_cancel (h.trans (decomp t).symm))

lemma similar (σ τ : Perm α) (h : IsConj (P σ) (P τ)) :
    σ.fullCycleType = τ.fullCycleType := by
  obtain ⟨u, hu⟩ := h
  have eq : (P σ).charpoly = (P τ).charpoly := by
    calc
      _ = (u.val * P σ * (u⁻¹).val).charpoly := by
        rw [charpoly_mul_comm, ← mul_assoc, u.inv_mul, one_mul]
      _ = _ := by rw [hu.eq, mul_assoc, u.mul_inv, mul_one]
  apply recover _ _ (fun _ h => Perm.pos_of_mem_fullCycleType h)
    (fun _ h => Perm.pos_of_mem_fullCycleType h)
  intro d hd
  have hz := Complex.isPrimitiveRoot_exp d hd.ne'
  rw [P,P,charpoly_permMatrixHom,charpoly_permMatrixHom] at eq
  rw [← (multiplicities hz _ (fun _ h => Perm.pos_of_mem_fullCycleType h)).2,
    ← (multiplicities hz _ (fun _ h => Perm.pos_of_mem_fullCycleType h)).2,eq]

set_option maxHeartbeats 600000 in
theorem m5 (σ : Perm α) :
    (P σ).charpoly = (σ.fullCycleType.map fun m => X ^ m - 1).prod ∧
    (∀ d : ℕ, 0 < d →
      rootMultiplicity (Complex.exp (2 * Real.pi * Complex.I / d)) (P σ).charpoly =
        (σ.fullCycleType.filter fun m => d ∣ m).card) ∧
    (∀ τ : Perm α, IsConj (P σ) (P τ) → σ.fullCycleType = τ.fullCycleType) ∧
    (∀ τ : Perm α, IsConj (P σ) (P τ) ↔ IsConj σ τ) := by
  refine ⟨charpoly_permMatrixHom σ, ?_, similar σ, ?_⟩
  · intro d hd
    rw [P, charpoly_permMatrixHom]
    exact (multiplicities (Complex.isPrimitiveRoot_exp d hd.ne') _
      (fun _ h => Perm.pos_of_mem_fullCycleType h)).2
  · intro τ
    refine ⟨fun h => Perm.isConj_of_cycleType_eq ?_, fun h =>
      (permMatrixHom (n := α) (R := ℂ)).map_isConj h⟩
    rw [← Perm.filter_fullCycleType_eq_cycleType, ← Perm.filter_fullCycleType_eq_cycleType,
      similar σ τ h]

end Arche.Lessons.Astra.ClaimsDevLinCanonicalJordanOneTinyEntry1.Shuffle

