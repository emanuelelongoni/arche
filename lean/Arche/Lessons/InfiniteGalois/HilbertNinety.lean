import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Tactic
import Arche.Lessons.Galois.Theorem90
import Arche.Lessons.InfiniteGalois.SharedCharacters

/-!
Hilbert's theorem 90 for continuous families on a Galois group of any degree. The infinite case is
reduced to a finite Galois layer; only the finite multiplicative form is imported.
-/

namespace Arche.Lessons.InfiniteGalois.HilbertNinety

open Topology IntermediateField

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Step 1. The additive form for a finite extension, by an element `y` with trace `1`. -/
theorem additiveFinite [FiniteDimensional K L] (a : Gal(L/K) → L)
    (law : ∀ s t, a (s * t) = a s + s (a t)) : ∃ b : L, ∀ s, a s = b - s b := by
  classical
  -- independence of the automorphisms: their sum is not the zero map
  have li := (linearIndependent_algHom_toLinearMap K L L).comp _
    (AlgEquiv.coe_toAlgHom_injective (R := K) (A₁ := L) (A₂ := L))
  obtain ⟨z, hz⟩ : ∃ z : L, ∑ t : Gal(L/K), t z ≠ 0 := by
    by_contra! h
    refine one_ne_zero (α := L) (Fintype.linearIndependent_iff.mp li (fun _ => 1) ?_ 1)
    ext x
    simpa [LinearMap.sum_apply] using h x
  set t₀ := ∑ t : Gal(L/K), t z with ht₀
  have fixed (s : Gal(L/K)) : s t₀ = t₀ := by
    rw [ht₀, map_sum]
    exact Fintype.sum_bijective (fun t => s * t) (Group.mulLeft_bijective s) _ _ fun _ => rfl
  let y := z / t₀
  have trace : ∑ t : Gal(L/K), t y = 1 := by
    simp only [y, map_div₀, fixed, ← Finset.sum_div]
    exact div_self hz
  refine ⟨∑ t, a t * t y, fun s => ?_⟩
  have key : s (∑ t, a t * t y) = ∑ t, a t * t y - a s := by
    calc s (∑ t, a t * t y) = ∑ t, (a (s * t) - a s) * (s * t) y := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [map_mul, law, add_sub_cancel_left]; rfl
      _ = ∑ t, (a t - a s) * t y :=
          Fintype.sum_bijective (fun t => s * t) (Group.mulLeft_bijective s) _ _ fun _ => rfl
      _ = _ := by simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, trace, mul_one]
  rw [key, sub_sub_cancel]

/-- Step 2, for both laws at once. If `f` is locally constant, does not change when an element of
the "kernel" is multiplied on the right, and is moved by `τ` when such a `τ` is multiplied on the
left, then `f` lives on a finite Galois layer. -/
theorem descent [IsGalois K L] (f : Gal(L/K) → L) (cont : IsLocallyConstant f)
    (right : ∀ s t, f t = f 1 → f (s * t) = f s)
    (left : ∀ s t, f t = f 1 → f (t * s) = t (f s)) :
    ∃ E : FiniteGaloisIntermediateField K L, (∀ s, f s ∈ E.toIntermediateField) ∧
      ∀ s t : Gal(L/K), (∀ x ∈ E.toIntermediateField, s x = t x) → f s = f t := by
  have near : {s | f s = f 1} ∈ 𝓝 (1 : Gal(L/K)) :=
    (cont.isOpen_fiber (f 1)).mem_nhds rfl
  obtain ⟨E, fin, nor, sub⟩ := (krullTopology_mem_nhds_one_iff_of_normal K L _).mp near
  have : IsGalois K E := {}
  have normal : E.fixingSubgroup.Normal := (InfiniteGalois.normal_iff_isGalois E).mpr this
  refine ⟨⟨E⟩, fun s => ?_, fun s t h => ?_⟩
  · -- the value at `s` is fixed by `U`, whose fixed field is `E`
    change f s ∈ E
    rw [← InfiniteGalois.fixedField_fixingSubgroup E, mem_fixedField_iff]
    intro t ht
    have conj : s⁻¹ * t * s ∈ E.fixingSubgroup := by
      simpa using normal.conj_mem t ht s⁻¹
    rw [← left s t (sub ht), show t * s = s * (s⁻¹ * t * s) by group]
    exact right _ _ (sub conj)
  · -- `s` and `t` are in one coset of `U`
    have mem : t⁻¹ * s ∈ E.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      rw [AlgEquiv.mul_apply, h x hx]
      exact t.symm_apply_apply x
    have := right t _ (sub mem)
    rwa [mul_inv_cancel_left] at this

/-- Step 3, the passage to the layer: a map as in the second step is induced by a map on the group
of the layer, because every automorphism of the layer is a restriction. -/
theorem induced [IsGalois K L] (E : FiniteGaloisIntermediateField K L) (f : Gal(L/K) → L)
    (val : ∀ s, f s ∈ E.toIntermediateField)
    (dep : ∀ s t : Gal(L/K), (∀ x ∈ E.toIntermediateField, s x = t x) → f s = f t) :
    ∃ g : Gal(E/K) → E, ∀ s, (g (AlgEquiv.restrictNormalHom E s) : L) = f s := by
  have onto := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := E) L
  choose lift hlift using onto
  refine ⟨fun r => ⟨f (lift r), val _⟩, fun s => dep _ _ fun x hx => ?_⟩
  have := congrArg (fun r : Gal(E/K) => ((r ⟨x, hx⟩ : E) : L))
    (hlift (AlgEquiv.restrictNormalHom E s))
  simpa [AlgEquiv.restrictNormalHom_apply] using this

/-- fld.infinite-galois.hilbert-ninety.proof, assertion (a). -/
theorem multiplicative [IsGalois K L] (c : Gal(L/K) → L) (nz : ∀ s, c s ≠ 0)
    (cont : IsLocallyConstant c) (law : ∀ s t, c (s * t) = c s * s (c t)) :
    ∃ b : L, b ≠ 0 ∧ ∀ s, c s = b / s b := by
  have one : c 1 = 1 := by
    have h := law 1 1
    rw [mul_one, AlgEquiv.one_apply] at h
    exact (mul_eq_left₀ (nz 1)).mp h.symm
  obtain ⟨E, val, dep⟩ := descent c cont
    (fun s t h => by rw [law, h, one, map_one, mul_one])
    (fun s t h => by rw [law, h, one, one_mul])
  obtain ⟨g, hg⟩ := induced E c val dep
  have onto := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := E) L
  obtain ⟨b, hb, h⟩ := (Galois.Theorem90.theorem90 K E).1 g
    (fun r => by
      obtain ⟨s, rfl⟩ := onto r
      intro h0
      exact nz s (by rw [← hg, h0]; rfl))
    (fun r r' => by
      obtain ⟨s, rfl⟩ := onto r
      obtain ⟨t, rfl⟩ := onto r'
      apply Subtype.val_injective
      rw [← map_mul, hg, law, MulMemClass.coe_mul, hg, AlgEquiv.restrictNormalHom_apply, hg])
  refine ⟨b, fun h0 => hb (Subtype.val_injective h0), fun s => ?_⟩
  rw [← hg, h, ← AlgEquiv.restrictNormalHom_apply E.toIntermediateField s b]
  rfl

/-- fld.infinite-galois.hilbert-ninety.proof, assertion (b). -/
theorem additive [IsGalois K L] (a : Gal(L/K) → L)
    (cont : IsLocallyConstant a) (law : ∀ s t, a (s * t) = a s + s (a t)) :
    ∃ b : L, ∀ s, a s = b - s b := by
  have one : a 1 = 0 := by simpa using law 1 1
  obtain ⟨E, val, dep⟩ := descent a cont
    (fun s t h => by rw [law, h, one, map_zero, add_zero])
    (fun s t h => by rw [law, h, one, zero_add])
  obtain ⟨g, hg⟩ := induced E a val dep
  have onto := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := E) L
  obtain ⟨b, h⟩ := additiveFinite g
    (fun r r' => by
      obtain ⟨s, rfl⟩ := onto r
      obtain ⟨t, rfl⟩ := onto r'
      apply Subtype.val_injective
      rw [← map_mul, hg, law, AddMemClass.coe_add, hg, AlgEquiv.restrictNormalHom_apply, hg])
  refine ⟨b, fun s => ?_⟩
  rw [← hg, h, ← AlgEquiv.restrictNormalHom_apply E.toIntermediateField s b]
  rfl

/-- fld.infinite-galois.hilbert-ninety.proof, assertion (c) (step 4). The partial sums
`x + σ(x) + ⋯ + σ^(i-1)(x)` depend only on `σ^i` and satisfy the additive law. -/
theorem cyclic [FiniteDimensional K L] (s : Gal(L/K)) (gen : ∀ t, t ∈ Subgroup.zpowers s)
    (x : L) (trace : ∑ t : Gal(L/K), t x = 0) : ∃ b : L, x = b - s b := by
  classical
  let P := fun i => ∑ j ∈ Finset.range i, (s ^ j) x
  have add (i j) : P (i + j) = P i + (s ^ i) (P j) := by
    simp only [P, Finset.sum_range_add, map_sum, pow_add, AlgEquiv.mul_apply]
  have full : P (orderOf s) = 0 := by
    rw [← trace]
    have fin := isOfFinOrder_of_finite s
    unfold P
    rw [← Fin.sum_univ_eq_sum_range]
    refine Fintype.sum_bijective (fun i : Fin (orderOf s) => s ^ i.val)
      ⟨Subtype.val_injective.comp (finEquivPowers fin).injective, fun t => ?_⟩ _ _ fun _ => rfl
    exact ⟨(finEquivPowers fin).symm ⟨t, mem_powers_iff_mem_zpowers.mpr (gen t)⟩,
      congrArg Subtype.val ((finEquivPowers fin).apply_symm_apply _)⟩
  have multiples (k) : P (orderOf s * k) = 0 := by
    induction k with
    | zero => simp [P]
    | succ k ih => rw [Nat.mul_succ, add, ih, full, map_zero, add_zero]
  have period (i) : P i = P (i % orderOf s) := by
    conv_lhs => rw [← Nat.mod_add_div i (orderOf s), add, multiples, map_zero, add_zero]
  have sur (t) : ∃ i : ℕ, s ^ i = t := mem_powers_iff_mem_zpowers.mpr (gen t)
  choose e he using sur
  have value (i : ℕ) : P (e (s ^ i)) = P i := by
    rw [period, period i]
    exact congrArg P (pow_eq_pow_iff_modEq.mp (he _))
  obtain ⟨b, hb⟩ := additiveFinite (fun t => P (e t)) (fun t u => by
    conv_lhs => rw [← he t, ← he u, ← pow_add, value, add, he t])
  refine ⟨b, ?_⟩
  have := hb (s ^ 1)
  rwa [value, pow_one, show P 1 = x by simp [P]] at this

/-- The converse remark of the statement: every `b` gives continuous maps with the two laws. -/
theorem converse [IsGalois K L] (b : L) :
    (b ≠ 0 → IsLocallyConstant (fun s : Gal(L/K) => b / s b) ∧
      ∀ s t : Gal(L/K), b / (s * t) b = b / s b * s (b / t b)) ∧
    IsLocallyConstant (fun s : Gal(L/K) => b - s b) ∧
      ∀ s t : Gal(L/K), b - (s * t) b = b - s b + s (b - t b) := by
  have orbit : IsLocallyConstant (fun s : Gal(L/K) => s b) :=
    SharedCharacters.locallyConstant_of_orbit _ b fun _ _ h => h
  refine ⟨fun hb => ⟨orbit.comp (fun y => b / y), fun s t => ?_⟩,
    orbit.comp (fun y => b - y), fun s t => ?_⟩
  · have hs : s b ≠ 0 := (map_ne_zero s).mpr hb
    rw [map_div₀, AlgEquiv.mul_apply, div_mul_div_cancel₀ hs]
  · rw [map_sub, AlgEquiv.mul_apply]; ring

/-- fld.infinite-galois.hilbert-ninety.proof. All three assertions; continuity is continuity for
the Krull topology on the group and the discrete topology `⊥` on `L`. -/
theorem hilbertNinety (K L : Type*) [Field K] [Field L] [Algebra K L] [IsGalois K L] :
    (∀ c : Gal(L/K) → L, (∀ s, c s ≠ 0) → Continuous[_, ⊥] c →
      (∀ s t, c (s * t) = c s * s (c t)) → ∃ b : L, b ≠ 0 ∧ ∀ s, c s = b / s b) ∧
    (∀ a : Gal(L/K) → L, Continuous[_, ⊥] a →
      (∀ s t, a (s * t) = a s + s (a t)) → ∃ b : L, ∀ s, a s = b - s b) ∧
    (∀ [FiniteDimensional K L] (s : Gal(L/K)), (∀ t, t ∈ Subgroup.zpowers s) →
      ∀ x : L, ∑ t : Gal(L/K), t x = 0 → ∃ b : L, x = b - s b) := by
  let _ : TopologicalSpace L := ⊥
  have : DiscreteTopology L := ⟨rfl⟩
  exact ⟨fun c nz cont => multiplicative c nz ((IsLocallyConstant.iff_continuous c).mpr cont),
    fun a cont => additive a ((IsLocallyConstant.iff_continuous a).mpr cont),
    fun s gen x => cyclic s gen x⟩

end Arche.Lessons.InfiniteGalois.HilbertNinety
